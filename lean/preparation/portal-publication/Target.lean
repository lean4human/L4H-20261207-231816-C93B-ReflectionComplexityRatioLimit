import Mathlib

open scoped Topology

/-- The length-`n` contiguous factor beginning at index `i`. -/
def ReflectionComplexity.factor {A : Type*} (x : ℕ → A) (n i : ℕ) : Fin n → A :=
  fun k => x (i + k)

/-- The distinct length-`n` factors occurring in the sequence. -/
noncomputable def ReflectionComplexity.factors {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) :
    Finset (Fin n → A) := by
  classical
  exact Finset.univ.filter fun w => ∃ i, w = ReflectionComplexity.factor x n i

theorem ReflectionComplexity.mem_factors {A : Type*} [Fintype A] {x : ℕ → A} {n : ℕ}
    {w : Fin n → A} : w ∈ ReflectionComplexity.factors x n ↔ ∃ i, w = ReflectionComplexity.factor x n i := by
  classical
  simp [ReflectionComplexity.factors]

def ReflectionComplexity.reverseWord {A : Type*} {n : ℕ} (w : Fin n → A) : Fin n → A :=
  w ∘ Fin.rev

def ReflectionComplexity.reflectivelyEquivalent {A : Type*} {n : ℕ} (u v : Fin n → A) : Prop :=
  v = u ∨ v = ReflectionComplexity.reverseWord u

/-- Restrict equality up to reversal to the factors that actually occur. -/
def ReflectionComplexity.reflectionSetoid {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) :
    Setoid ↥(ReflectionComplexity.factors x n) where
  r u v := ReflectionComplexity.reflectivelyEquivalent u.val v.val
  iseqv := by
    have reverseReverse (w : Fin n → A) : ReflectionComplexity.reverseWord (ReflectionComplexity.reverseWord w) = w := by
      funext k
      simp [ReflectionComplexity.reverseWord]
    change Equivalence (fun u v : ↥(ReflectionComplexity.factors x n) => v.val = u.val ∨ v.val = ReflectionComplexity.reverseWord u.val)
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro u v h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, reverseReverse])
    · intro u v w huv hvw
      rcases huv with huv | huv <;> rcases hvw with hvw | hvw
      · exact Or.inl (hvw.trans huv)
      · exact Or.inr (by rw [hvw, huv])
      · exact Or.inr (hvw.trans huv)
      · exact Or.inl (by rw [hvw, huv, reverseReverse])

noncomputable def ReflectionComplexity.factorComplexity {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) : ℕ :=
  (ReflectionComplexity.factors x n).card

/-- Every length has a factor, including the empty factor at length zero. -/
theorem ReflectionComplexity.factorComplexity_pos {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) :
    0 < ReflectionComplexity.factorComplexity x n := by
  exact Finset.card_pos.mpr ⟨ReflectionComplexity.factor x n 0, ReflectionComplexity.mem_factors.mpr ⟨0, rfl⟩⟩

theorem ReflectionComplexity.ratio_denominator_pos {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) :
    0 < (ReflectionComplexity.factorComplexity x n : ℝ) := by
  exact_mod_cast ReflectionComplexity.factorComplexity_pos x n

noncomputable def ReflectionComplexity.reflectionComplexity {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) : ℕ :=
  Nat.card (Quotient (ReflectionComplexity.reflectionSetoid x n))

noncomputable def ReflectionComplexity.ratio {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) : ℝ :=
  (ReflectionComplexity.reflectionComplexity x n : ℝ) / (ReflectionComplexity.factorComplexity x n : ℝ)

/-- Allouche, Campbell, Li, Shallit and Stipulanti, Conjecture 29 (arXiv v4). -/
def wishpool_target_prop : Prop :=
  ∀ (A : Type) [Fintype A] (x : ℕ → A) (L : ℝ),
    Filter.Tendsto (ReflectionComplexity.ratio x) Filter.atTop (𝓝 L) →
      L = (1 : ℝ) / 2 ∨ L = 1

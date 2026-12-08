import Target

open scoped Topology

open ReflectionComplexity

/-- The binary periodic sequence `(011)^ω` from Remark 40. -/
def ReflectionComplexityConjecture29.periodThree (i : ℕ) : Bool :=
  decide ((i : ZMod 3) ≠ 0)

open ReflectionComplexityConjecture29

/-- A length-`n` word whose zeroes occur at the indicated residue. -/
private def ReflectionComplexityConjecture29.residueWord (n : ℕ) (a : ZMod 3) : Fin n → Bool :=
  fun k => decide (((k : ℕ) : ZMod 3) ≠ a)

private theorem ReflectionComplexityConjecture29.factor_periodThree (n i : ℕ) :
    factor periodThree n i = residueWord n (-(i : ZMod 3)) := by
  funext k
  unfold factor periodThree residueWord
  rw [Nat.cast_add]
  congr 1
  apply propext
  apply not_congr
  constructor <;> intro h <;> linear_combination h

private theorem ReflectionComplexityConjecture29.residueWord_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (residueWord n) := by
  intro a b h
  let k : Fin n := ⟨a.val, (ZMod.val_lt a).trans_le hn⟩
  have hk := congrFun h k
  change decide ((a.val : ZMod 3) ≠ a) = decide ((a.val : ZMod 3) ≠ b) at hk
  simpa using hk.symm

private def ReflectionComplexityConjecture29.residueFactor (n : ℕ) (a : ZMod 3) : ↥(factors periodThree n) :=
  ⟨residueWord n a, mem_factors.mpr ⟨(-a).val, by
    rw [factor_periodThree, ZMod.natCast_zmod_val, neg_neg]⟩⟩

private noncomputable def ReflectionComplexityConjecture29.factorsEquiv {n : ℕ} (hn : 3 ≤ n) :
    ZMod 3 ≃ ↥(factors periodThree n) :=
  Equiv.ofBijective (residueFactor n) ⟨
    fun _ _ h => residueWord_injective hn (congrArg Subtype.val h),
    fun w => by
      obtain ⟨i, hi⟩ := mem_factors.mp w.property
      exact ⟨-(i : ZMod 3), Subtype.ext ((factor_periodThree n i).symm.trans hi.symm)⟩⟩

theorem ReflectionComplexityConjecture29.factorComplexity_periodThree {n : ℕ} (hn : 3 ≤ n) :
    factorComplexity periodThree n = 3 := by
  change (factors periodThree n).card = 3
  rw [← Fintype.card_coe, ← Fintype.card_congr (factorsEquiv hn), ZMod.card]

private theorem ReflectionComplexityConjecture29.reverse_residueWord (n : ℕ) (a : ZMod 3) :
    reverseWord (residueWord n a) = residueWord n (((n - 1 : ℕ) : ZMod 3) - a) := by
  funext k
  have hk : (k : ℕ) ≤ n - 1 := by have := k.isLt; omega
  have hrev : (k.rev : ℕ) = n - 1 - (k : ℕ) := by rw [Fin.val_rev]; omega
  unfold reverseWord residueWord
  simp only [Function.comp_apply, hrev, Nat.cast_sub hk]
  congr 1
  apply propext
  apply not_congr
  constructor <;> intro h <;> linear_combination -h

private def ReflectionComplexityConjecture29.residueClass (t a : ZMod 3) : Bool :=
  decide (a + a = t)

private theorem ReflectionComplexityConjecture29.residueClass_eq_iff (t a b : ZMod 3) :
    residueClass t a = residueClass t b ↔ b = a ∨ b = t - a := by
  revert t a b
  decide

private theorem ReflectionComplexityConjecture29.residueClass_surjective (t : ZMod 3) :
    Function.Surjective (residueClass t) := by
  change ∀ b : Bool, ∃ a : ZMod 3, residueClass t a = b
  revert t
  decide

private theorem ReflectionComplexityConjecture29.factorClass_eq_iff {n : ℕ} (hn : 3 ≤ n) (a b : ZMod 3) :
    Quotient.mk (reflectionSetoid periodThree n) (residueFactor n a) =
        Quotient.mk (reflectionSetoid periodThree n) (residueFactor n b) ↔
      residueClass ((n - 1 : ℕ) : ZMod 3) a = residueClass ((n - 1 : ℕ) : ZMod 3) b := by
  rw [Quotient.eq_iff_equiv, residueClass_eq_iff]
  change reflectivelyEquivalent (residueWord n a) (residueWord n b) ↔ _
  unfold reflectivelyEquivalent
  rw [reverse_residueWord, (residueWord_injective hn).eq_iff,
    (residueWord_injective hn).eq_iff]

private noncomputable def ReflectionComplexityConjecture29.reflectionClassesEquiv {n : ℕ} (hn : 3 ≤ n) :
    Quotient (reflectionSetoid periodThree n) ≃ Bool := by
  let classify : Quotient (reflectionSetoid periodThree n) → Bool :=
    Quotient.lift (fun w => residueClass ((n - 1 : ℕ) : ZMod 3) ((factorsEquiv hn).symm w))
      (by
        intro u v huv
        obtain ⟨a, rfl⟩ := (factorsEquiv hn).surjective u
        obtain ⟨b, rfl⟩ := (factorsEquiv hn).surjective v
        simpa only [Equiv.symm_apply_apply] using
          (factorClass_eq_iff hn a b).mp (Quotient.sound huv))
  have hclassify (a : ZMod 3) :
      classify (Quotient.mk (reflectionSetoid periodThree n) (residueFactor n a)) =
        residueClass ((n - 1 : ℕ) : ZMod 3) a :=
    congrArg (residueClass ((n - 1 : ℕ) : ZMod 3)) ((factorsEquiv hn).symm_apply_apply a)
  refine Equiv.ofBijective classify ⟨?_, ?_⟩
  · intro u v huv
    obtain ⟨u, rfl⟩ := Quotient.exists_rep u
    obtain ⟨v, rfl⟩ := Quotient.exists_rep v
    obtain ⟨a, rfl⟩ := (factorsEquiv hn).surjective u
    obtain ⟨b, rfl⟩ := (factorsEquiv hn).surjective v
    exact (factorClass_eq_iff hn a b).mpr ((hclassify a).symm.trans (huv.trans (hclassify b)))
  · intro c
    obtain ⟨a, ha⟩ := residueClass_surjective ((n - 1 : ℕ) : ZMod 3) c
    exact ⟨_, (hclassify a).trans ha⟩

theorem ReflectionComplexityConjecture29.reflectionComplexity_periodThree {n : ℕ} (hn : 3 ≤ n) :
    reflectionComplexity periodThree n = 2 := by
  unfold reflectionComplexity
  rw [Nat.card_congr (reflectionClassesEquiv hn), Nat.card_eq_fintype_card]
  decide

theorem ReflectionComplexityConjecture29.ratio_tendsto :
    Filter.Tendsto (ratio periodThree) Filter.atTop (𝓝 (2 / 3 : ℝ)) := by
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  simp [ratio, factorComplexity_periodThree hn, reflectionComplexity_periodThree hn]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  rcases h Bool ReflectionComplexityConjecture29.periodThree (2 / 3)
      ReflectionComplexityConjecture29.ratio_tendsto with hhalf | hone
  · norm_num at hhalf
  · norm_num at hone

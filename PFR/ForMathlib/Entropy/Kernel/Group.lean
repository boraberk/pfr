module

public import PFR.ForMathlib.Entropy.Kernel.MutualInfo
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Kernel entropy and mutual information in a commutative group

## Main definitions

## Main results

-/

public section

open MeasureTheory ProbabilityTheory

variable {Ω Ω' Ω'' Ω''' G T : Type*}
  [MeasurableSpace T]
  [MeasurableSpace G] [MeasurableSingletonClass G] [Group G] [Countable G]
  {κ : Kernel T G} {μ : Measure T}



namespace ProbabilityTheory.Kernel

@[to_additive]
lemma entropy_inv (κ : Kernel T G) (μ : Measure T) : Hk[map κ (·⁻¹), μ] = Hk[κ, μ] :=
  entropy_map_of_injective κ μ inv_injective measurable_inv

@[to_additive]
lemma entropy_div_comm (κ : Kernel T (G × G)) (μ : Measure T) :
    Hk[map κ (fun p ↦ p.1 / p.2), μ]
      = Hk[map κ (fun p ↦ p.2 / p.1), μ] := by
  rw [← entropy_inv, Kernel.map_map _ (by fun_prop) (by fun_prop)]
  congr with x
  simp

variable [Countable T] [MeasurableSingletonClass T]





@[to_additive]
lemma entropy_snd_sub_mutualInfo_le_entropy_map_div
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    Hk[snd κ, μ] - Ik[κ, μ] ≤ Hk[map κ (fun p ↦ p.1 / p.2), μ] := by
      rcases eq_zero_or_isMarkovKernel κ with rfl | hκ'
      · simp
      rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ'
      · simp
      have : Nonempty (G × G) := nonempty_of_isProbabilityMeasure_of_isMarkovKernel μ κ
      inhabit (G × G)
      have : Nonempty G := by simp_all
      rw [mutualInfo_eq_snd_sub hκ]
      have hf : Measurable (fun p : G × G ↦ p.1 / p.2) := .of_discrete
      ring_nf
      calc
        Hk[condKernel κ, μ ⊗ₘ fst κ] = Hk[snd ((condKernel κ) ⊗ₖ
            (deterministic (fun x : (T × G) × G ↦ x.1.2 / x.2)
            .of_discrete)), μ ⊗ₘ fst κ] := by
          symm
          apply entropy_snd_compProd_deterministic_of_injective _ _ fun t ↦ div_right_injective (b := t.2)
        _ = Hk[condKernel (map κ (fun p ↦ (p.1, p.1 / p.2))),
          μ ⊗ₘ fst κ] := entropy_congr (condKernel_map_prodMk_left κ μ (fun p ↦ p.1 / p.2)).symm
        _ = Hk[condKernel (map κ (fun p ↦ (p.1, p.1 / p.2))),
          μ ⊗ₘ fst (map κ (fun p ↦ (p.1, p.1 / p.2)))] := by
            congr 2 with x
            rw [fst_map_prod _ hf, fst_apply, map_apply _ measurable_fst]
        _ ≤ Hk[snd (map κ (fun p ↦ (p.1, p.1 / p.2))), μ] :=
          entropy_condKernel_le_entropy_snd hκ.map
        _ = Hk[map κ (fun p ↦ p.1 / p.2), μ] := by simp [snd_map_prod]

@[to_additive]
lemma entropy_fst_sub_mutualInfo_le_entropy_map_div
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    Hk[fst κ, μ] - Ik[κ, μ] ≤ Hk[map κ (fun p ↦ p.1 / p.2), μ] := by
    have h := entropy_snd_sub_mutualInfo_le_entropy_map_div (swapRight κ) μ hκ.swapRight
    simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
    refine h.trans_eq ?_
    have : (fun p : G × G ↦ p.1 / p.2) ∘ Prod.swap = (fun p ↦ p.2 / p.1) := rfl
    grind [entropy_div_comm]



@[to_additive]
lemma max_entropy_sub_mutualInfo_le_entropy_div
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max (Hk[fst κ, μ]) (Hk[snd κ, μ]) - Ik[κ, μ]
      ≤ Hk[map κ (fun p ↦ p.1 / p.2), μ] := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_div _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_div _ _ hκ⟩


@[to_additive max_entropy_le_entropy_sub_prod]
lemma max_entropy_le_entropy_div_prod
    (κ : Kernel T G) [IsMarkovKernel κ] (η : Kernel T G) [IsMarkovKernel η]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    max (Hk[κ, μ]) (Hk[η, μ]) ≤ Hk[map (κ ×ₖ η) (fun p ↦ p.1 / p.2), μ] := by
  calc max (Hk[κ, μ]) (Hk[η, μ])
    = max (Hk[κ, μ]) (Hk[η, μ]) - Ik[κ ×ₖ η, μ] := by
        simp_all
  _ ≤ Hk[map (κ ×ₖ η) (fun p ↦ p.1 / p.2), μ] := by
        convert max_entropy_sub_mutualInfo_le_entropy_div (κ ×ₖ η) μ (hκ.prod hη)
        · simp
        simp

end ProbabilityTheory.Kernel

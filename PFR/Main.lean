module

public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.GroupTheory.Complement
public import PFR.Endgame
public import PFR.HundredPercent

import PFR.Mathlib.Data.ZMod.Basic

/- In this file the power notation will always mean the base and exponent are real numbers. -/
local macro_rules | `($x ^ $y) => `(HPow.hPow ($x : ℝ) ($y : ℝ))
macro "lg" : tactic => `(tactic| refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_)
macro "lgr" : tactic => `(tactic| (lg; simp (disch := positivity) [Real.log_mul, Real.log_rpow]; ring))

/-!
# Polynomial Freiman-Ruzsa conjecture

Here we prove the polynomial Freiman-Ruzsa conjecture.
-/

public section

open ProbabilityTheory MeasureTheory Real Set Fintype Function
open scoped Pointwise

universe u

namespace ProbabilityTheory
variable {G Ω : Type*} [AddCommGroup G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {A B : Finset G}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {U V : Ω → G}

/-- Given two independent random variables `U` and `V` uniformly distributed respectively on `A`
and `B`, then `U = V` with probability `#(A ∩ B) / #A ⬝ #B`. -/
lemma IsUniform.measureReal_preimage_sub_zero [DecidableEq G] (Uunif : IsUniform A U)
    (Umeas : Measurable U) (Vunif : IsUniform B V) (Vmeas : Measurable V) (h_indep : IndepFun U V) :
    (ℙ : Measure Ω).real ((U - V) ⁻¹' {0})
      = (A ∩ B).card / (A.card * B.card) := by
  nfG
  have : (U - V) ⁻¹' {0} = ⋃ (g : G), (U ⁻¹' {g} ∩ V⁻¹' {g}) := by
    ext ω; simp [sub_eq_zero, eq_comm]
  rw [this, measureReal_iUnion_fintype _ (by measurability)]
  swap
  · intro g g' hgg'
    grind
  let W : Finset G := A ∩ B
  calc
    ∑ p, (ℙ : Measure Ω).real (U ⁻¹' {p} ∩ V ⁻¹' {p})
      = ∑ p, (ℙ : Measure Ω).real (U ⁻¹' {p}) * (ℙ : Measure Ω).real (V ⁻¹' {p}) := by
        apply sum_congr _ _ (fun g ↦ ?_)
        rw [h_indep.measureReal_inter_preimage_eq_mul .of_discrete .of_discrete]
    _ = ∑ p ∈ W, (ℙ : Measure Ω).real (U ⁻¹' {p}) * (ℙ : Measure Ω).real (V ⁻¹' {p}) := by
        apply (Finset.sum_subset W.subset_univ _).symm
        intro i _ hi
        obtain hi | hi : i ∉ A ∨ i ∉ B := by grind
        · grind [Uunif.measureReal_preimage_of_nmem]
        grind [Vunif.measureReal_preimage_of_nmem]
    _ = ∑ p ∈ W, (1 / A.card : ℝ) * (1 / B.card) := by
        congr! 1 with i hi
        replace hi : i ∈ A ∧ i ∈ B := by simpa [W] using hi
        simp_all [Uunif.measureReal_preimage_of_mem, Vunif.measureReal_preimage_of_mem]
    _ = (W.card : ℝ) / (A.card * B.card) := by simp [div_eq_inv_mul]; ring

/-- Given two independent random variables `U` and `V` uniformly distributed respectively on `A`
and `B`, then `U = V + x` with probability `# (A ∩ (B + x)) / #A ⬝ #B`. -/
lemma IsUniform.measureReal_preimage_sub [DecidableEq G] (Uunif : IsUniform A U)
    (Umeas : Measurable U) (Vunif : IsUniform B V) (Vmeas : Measurable V) (h_indep : IndepFun U V)
    (x : G) :
    (ℙ : Measure Ω).real ((U - V) ⁻¹' {x}) = (A ∩ (B + {x})).card / (A.card * B.card) := by
  classical
  let W := fun ω ↦ V ω + x
  have Wunif : IsUniform (B + {x} : Set G) W := by
    simpa [W, Function.comp_def] using Vunif.comp (add_left_injective x)
  have Wmeas : Measurable W := Vmeas.add_const _
  have UWindep : IndepFun U W := by
    have : Measurable (fun g ↦ g + x) := measurable_add_const x
    exact h_indep.comp measurable_id this
  have : (U - V) ⁻¹' {x} = (U - W) ⁻¹' {0} := by
    ext ω
    simp [W, ← sub_eq_zero (b := x)]
    abel_nf
  have h : (B : Set G)+{x} = (B+{x}:Finset G) := by simp
  rw [h] at Wunif
  simp [this, Uunif.measureReal_preimage_sub_zero Umeas Wunif Wmeas UWindep]

end ProbabilityTheory


/-- Record positivity results that are useful in the proof of PFR. -/
lemma PFR_conjecture_pos_aux {G : Type*} [AddCommGroup G] {A : Set G} (hA : A.Finite) {K : ℝ}
    (hA₀ : A.Nonempty) (hAK : (A - A).ncard ≤ K * A.ncard) :
    (0 : ℝ) < A.ncard ∧ (0 : ℝ) < (A - A).ncard ∧ 0 < K := by
  have card_AA_pos : (0 : ℝ) < (A - A).ncard := by simpa [Set.ncard_pos (hA.sub hA)]
  have KA_pos : 0 < K ∧ (0 : ℝ) < A.ncard := by
    have I : ¬ (A.ncard : ℝ) < 0 := by simp
    simpa [Nat.cast_pos, I, and_false, or_false] using mul_pos_iff.1 (card_AA_pos.trans_le hAK)
  simp_all

lemma PFR_conjecture_pos_aux' {G : Type*} [AddCommGroup G] {A : Set G} (hA : A.Finite) {K : ℝ}
    (hA₀ : A.Nonempty) (hAK : (A + A).ncard ≤ K * A.ncard) :
    (0 : ℝ) < A.ncard ∧ (0 : ℝ) < (A + A).ncard ∧ 0 < K := by
  have card_AA_pos : (0 : ℝ) < (A + A).ncard := by simpa [Set.ncard_pos (hA.add hA)]
  have KA_pos : 0 < K ∧ (0 : ℝ) < A.ncard := by
    have I : ¬ (A.ncard : ℝ) < 0 := by simp
    simpa [Nat.cast_pos, I, and_false, or_false] using mul_pos_iff.1 (card_AA_pos.trans_le hAK)
  simp_all

variable {G : Type*} [AddCommGroup G] {A : Set G} {K : ℝ} [Countable G]

/-- A uniform distribution on a set whose difference set has relative size at most `K`
has self Rusza distance at most `log K`. -/
theorem rdist_le_of_isUniform_of_card_sub_le [A_fin : Finite A] [MeasurableSpace G]
    [MeasurableSingletonClass G]
    (hA₀ : A.Nonempty) (hA : (A - A).ncard ≤ K * A.ncard)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {U₀ : Ω → G}
    (U₀unif : IsUniform A U₀) (U₀meas : Measurable U₀) : d[U₀ # U₀] ≤ log K := by
  obtain ⟨A_pos, AA_pos, K_pos⟩ : (0 : ℝ) < A.ncard ∧ (0 : ℝ) < (A - A).ncard ∧ 0 < K :=
    PFR_conjecture_pos_aux A.toFinite hA₀ hA
  rcases independent_copies_two U₀meas U₀meas with ⟨Ω, mΩ, U, U', hP, hU, hU', UU'_indep, idU, idU'⟩
  have Uunif : IsUniform A U := U₀unif.of_identDistrib idU.symm .of_discrete
  have U'unif : IsUniform A U' := U₀unif.of_identDistrib idU'.symm .of_discrete
  have IU : d[U # U'] ≤ log K := by
    have I : H[U - U'] ≤ log (A - A).ncard := by
      apply entropy_le_log_card_of_mem_finite (Set.Finite.sub A_fin A_fin) (hU.sub hU')
      filter_upwards [Uunif.ae_mem, U'unif.ae_mem] with ω h1 h2
      exact Set.sub_mem_sub h1 h2
    have J : log (A - A).ncard ≤ log K + log A.ncard := by
      rw [← log_mul K_pos.ne' A_pos.ne']; gcongr
    rw [UU'_indep.rdist_eq hU hU', Uunif.entropy_eq' A_fin hU, U'unif.entropy_eq' A_fin hU']
    linarith
  grind [idU.rdist_congr]

variable [Module (ZMod 2) G]


variable [Finite G]



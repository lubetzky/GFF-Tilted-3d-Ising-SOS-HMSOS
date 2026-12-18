-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLabelSum
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
public import TiltedIsing.Impl.Reference.PositionShellCarrier
import TiltedIsing.Impl.RG.ReferencePlanarEndpointLimit
import Mathlib.Tactic

/-! # The size data of a plane label family from its plane coefficient mass

Step (b5), the scale comparison.  The plane words of the shell recursion carry the finite mass
`nativeJetPlaneFamilyMass` at `κ, ρ` and the engineering scale `s = (2^j)⁻¹`, whereas the lattice
side of step `j` asks for `PlaneLabelSizeData` at the momentum radius `2 * infraredScale D.shell j
= 2 d_* (2^j)⁻¹`.  The slot constant `planeSlotConst D` is a constant of the chart
(`‖referencePairCoordinates.symm‖ ‖D.A.symm‖ ‖planeLatticeEquiv‖`); no inequality
`planeSlotConst D * 2 d_* ≤ 1` holds in general.  The size data follows instead from the finite
mass when the free weight `ρ` compensates: if every block has derivative lists of length at most
two, then `(c s)^order ≤ c^(2 deg) s^order ≤ ρ^deg s^order` as soon as `1 ≤ c` and `c^2 ≤ ρ`.
Here `c = max 1 (planeSlotConst D * 2 d_*)`. -/

public section

open Classical MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

section Mass

variable (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
  (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The total variation of a block with positive degree is at most its weighted plane coefficient
mass divided by the constant weight. -/
theorem variation_le_nativeJetPlaneMass {κ ρ s r : ℝ} (hκ : 0 ≤ κ)
    (ℓ : I) (hℓ : 0 < deg ℓ) :
    ENNReal.ofReal (ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ *
        s ^ (∑ x, (dirs ℓ x).length) / s ^ 2) * (U ℓ).variation Set.univ ≤
      ENNReal.ofReal (ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ *
        s ^ (ordinaryJetOrder (dirs ℓ) + 0) / s ^ 2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U ℓ).variation := by
  have : Nonempty (Fin (deg ℓ) ⊕ Fin 0) := ⟨Sum.inl ⟨0, hℓ⟩⟩
  refine mul_le_mul' (by simp [ordinaryJetOrder]) ?_
  calc (U ℓ).variation Set.univ = ∫⁻ x, 1 ∂(U ℓ).variation := by simp
    _ ≤ _ := lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ _

/-- A finite plane coefficient mass of a family of blocks with derivative lists of length at most
two gives the size data of `PlaneLabelSizeData` at every momentum radius `R` with
`planeSlotConst D * R ≤ c * s`, provided `1 ≤ c` and `c ^ 2 ≤ ρ`. -/
theorem planeLabelSizeData_of_planeMass {κ ρ s r c R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hdeg : ∀ ℓ, 0 < deg ℓ) (hlen : ∀ ℓ x, (dirs ℓ x).length ≤ 2)
    (hmass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ s r dirs U ≠ ⊤)
    {R : ℝ} (hR : 0 ≤ R) (hc : 1 ≤ c) (hRs : planeSlotConst D * R ≤ c * s) (hρc : c ^ 2 ≤ ρ) :
    PlaneLabelSizeData D deg dirs U R := by
  have hterm (ℓ : I) : ENNReal.ofReal (ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ *
        s ^ (ordinaryJetOrder (dirs ℓ) + 0) / s ^ 2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U ℓ).variation ≠ ⊤ :=
    ENNReal.ne_top_of_tsum_ne_top hmass ℓ
  have hconst (ℓ : I) : 0 < ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ *
      s ^ (∑ x, (dirs ℓ x).length) / s ^ 2 := by positivity
  have hfin (ℓ : I) : (U ℓ).variation Set.univ ≠ ⊤ := by
    intro h
    refine hterm ℓ (top_unique ?_)
    calc (⊤ : ℝ≥0∞) = ENNReal.ofReal (ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ *
          s ^ (∑ x, (dirs ℓ x).length) / s ^ 2) * (U ℓ).variation Set.univ := by
          rw [h, ENNReal.mul_top (by simpa using hconst ℓ)]
      _ ≤ _ := variation_le_nativeJetPlaneMass deg dirs U hκ ℓ (hdeg ℓ)
  refine ⟨fun ℓ => ⟨(lt_top_iff_ne_top).mpr (hfin ℓ)⟩, fun N => ?_⟩
  have hsum : Summable (fun ℓ => (ENNReal.ofReal (ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ *
        s ^ (ordinaryJetOrder (dirs ℓ) + 0) / s ^ 2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U ℓ).variation).toReal) :=
    ENNReal.summable_toReal hmass
  have hc0 : 0 ≤ c := by linarith
  refine Summable.of_nonneg_of_le (fun ℓ => ?_) (fun ℓ => ?_)
    (hsum.mul_left (s ^ 2 / (Real.sqrt s) ^ N))
  · split_ifs
    · exact mul_nonneg (pow_nonneg (mul_nonneg (planeSlotConst_nonneg D) hR) _)
        ENNReal.toReal_nonneg
    · exact le_rfl
  · by_cases h : deg ℓ = N
    · simp only [h, ite_true]
      subst h
      have hm := ENNReal.toReal_mono (hterm ℓ) (variation_le_nativeJetPlaneMass deg dirs U hκ ℓ
        (hdeg ℓ))
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hconst ℓ).le] at hm
      have hv : (U ℓ).variation.real Set.univ = ((U ℓ).variation Set.univ).toReal := rfl
      rw [← hv] at hm
      have hv0 : 0 ≤ (U ℓ).variation.real Set.univ := ENNReal.toReal_nonneg
      set o := ∑ x, (dirs ℓ x).length with ho
      have ho2 : o ≤ 2 * deg ℓ := by
        calc o ≤ ∑ _x : Fin (deg ℓ), 2 := Finset.sum_le_sum fun x _ => hlen ℓ x
          _ = 2 * deg ℓ := by simp [mul_comm]
      have hpow : (planeSlotConst D * R) ^ o ≤ ρ ^ deg ℓ * s ^ o := by
        calc (planeSlotConst D * R) ^ o ≤ (c * s) ^ o :=
              pow_le_pow_left₀ (mul_nonneg (planeSlotConst_nonneg D) hR) hRs _
          _ = c ^ o * s ^ o := mul_pow _ _ _
          _ ≤ ρ ^ deg ℓ * s ^ o := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc c ^ o ≤ c ^ (2 * deg ℓ) := pow_le_pow_right₀ hc ho2
                _ = (c ^ 2) ^ deg ℓ := by rw [pow_mul]
                _ ≤ ρ ^ deg ℓ := pow_le_pow_left₀ (by positivity) hρc _
      have hsq : 0 < (Real.sqrt s) ^ deg ℓ := by positivity
      have hs2 : 0 < s ^ 2 := by positivity
      calc (planeSlotConst D * R) ^ o * (U ℓ).variation.real Set.univ
          ≤ (ρ ^ deg ℓ * s ^ o) * (U ℓ).variation.real Set.univ :=
            mul_le_mul_of_nonneg_right hpow hv0
        _ = s ^ 2 / (Real.sqrt s) ^ deg ℓ *
            (ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ * s ^ o / s ^ 2 *
              (U ℓ).variation.real Set.univ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
    · simp only [h, ite_false]
      exact mul_nonneg (by positivity) ENNReal.toReal_nonneg

/-- The size data at the radius `2 * infraredScale D.shell j` of the lattice step `j` from the
finite plane mass at the incoming scale `(2^j)⁻¹`, when `ρ` dominates the square of
`max 1 (planeSlotConst D * (2 d_*))`. -/
theorem planeLabelSizeData_of_inputMass (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hdeg : ∀ ℓ, 0 < deg ℓ) (hlen : ∀ ℓ x, (dirs ℓ x).length ≤ 2)
    (hmass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ ((2 : ℝ) ^ j)⁻¹ ((2 : ℝ) ^ j)⁻¹ dirs U ≠ ⊤)
    (hρc : (max 1 (planeSlotConst D * (2 * D.shell.dStar.val))) ^ 2 ≤ ρ) :
    PlaneLabelSizeData D deg dirs U (2 * infraredScale D.shell j) := by
  have hpos : 0 < ((2 : ℝ) ^ j)⁻¹ := by positivity
  have hd : 0 < D.shell.dStar.val := D.shell.dStar.property
  have hscale : infraredScale D.shell j = D.shell.dStar.val * ((2 : ℝ) ^ j)⁻¹ := by
    unfold infraredScale; rw [div_eq_mul_inv]
  have hR : 0 ≤ 2 * infraredScale D.shell j := by rw [hscale]; positivity
  refine planeLabelSizeData_of_planeMass D deg dirs U hκ hρ hpos hdeg hlen hmass
    (R := 2 * infraredScale D.shell j) hR
    (le_max_left _ _) ?_ hρc
  rw [hscale]
  calc planeSlotConst D * (2 * (D.shell.dStar.val * ((2 : ℝ) ^ j)⁻¹))
      = (planeSlotConst D * (2 * D.shell.dStar.val)) * ((2 : ℝ) ^ j)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le

end Mass

section Words

variable {I : Fin 2 → Type*}

/-- The ordinary sector of a plane word family of the shell recursion at step `j` has the size
data at the radius `2 * infraredScale D.shell j` of the lattice step, when the directions have
length at most two and `ρ ≥ (max 1 (planeSlotConst D * (2 d_*)))^2`. -/
theorem planeLabelSizeData_of_planeWords (D : AdaptedInfraredCutoffData)
    (labels : NativePositionWordLabels I) (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hlen : ∀ l x, (labels.directions 0 l x).length ≤ 2)
    (W : NativePositionPlaneWords labels κ ρ ((2 : ℝ) ^ j)⁻¹)
    (hρc : (max 1 (planeSlotConst D * (2 * D.shell.dStar.val))) ^ 2 ≤ ρ) :
    PlaneLabelSizeData D (labels.degree 0) (labels.directions 0) (W 0).val
      (2 * infraredScale D.shell j) :=
  planeLabelSizeData_of_inputMass D (labels.degree 0) (labels.directions 0) (W 0).val j hκ hρ
    (labels.positive 0) hlen (W 0).property.ne hρc

end Words

end TiltedIsing.Impl.Reference.Packet7R1
end

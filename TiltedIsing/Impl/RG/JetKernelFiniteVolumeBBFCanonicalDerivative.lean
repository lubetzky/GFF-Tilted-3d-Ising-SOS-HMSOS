-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFCanonicalStep
import Mathlib.Tactic

/-! # The marked derivative of the assembled quotient shell chart -/

public section
open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

section Branching

variable (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ) (htwist : ∀ w z, ‖twist w z‖ = 1)
  (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
  (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
  (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
  (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
  (κ ρ s cΓ lam : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
  (hlam : 0 < lam)
  (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤
    lam / s ^ 2)
  (ζ : ℂ) (hζ : ζ ≠ 0)
  (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)

include htwist ht hg hU hV hκ hρ hs hcΓ hlam hgl hζ hreserve

/-- The sum at a branching arity is continuous multilinear. Its
norm bound is proved on arbitrary incoming charts, including a slot
occupied by the chart error. -/
@[expose] noncomputable def finiteVolumeBBFColorChartHomogeneous (k : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (k + 2) => FiniteVolumeJetChart Γ)
      (FiniteVolumeJetChart Γ) := by
  let B := finiteVolumeBBFColorChartSumMultilinear Γ twist κ ρ s cΓ hρ hs ζ g (r := k + 1)
  have hsum (u : Fin (k + 2) → FiniteVolumeJetChart Γ) :=
    finiteVolumeBBFColorChartSum_envelope Γ twist htwist g ht U V hg hU hV
      κ ρ s cΓ lam hκ hρ hs hcΓ hlam.le hgl ζ hζ hreserve (r := k + 1) (by omega) u
  have habs (u : Fin (k + 2) → FiniteVolumeJetChart Γ) :
      Summable (fun d => B d u) := by
    simp only [B, finiteVolumeBBFColorChartSumMultilinear_apply]
    exact (hsum u).1
  let M : MultilinearMap ℂ (fun _ : Fin (k + 2) => FiniteVolumeJetChart Γ)
      (FiniteVolumeJetChart Γ) :=
    { toFun := fun u => ∑' d, B d u
      map_update_add' := by
        intro _ u i x y
        simp_rw [MultilinearMap.map_update_add]
        exact (habs _).tsum_add (habs _)
      map_update_smul' := by
        intro _ u i z x
        simp_rw [MultilinearMap.map_update_smul]
        exact tsum_const_smul'' z }
  refine M.mkContinuous (jetKernelOneStepMajorant k lam 1) (fun u => ?_)
  have h := (hsum u).2
  simp only [M, MultilinearMap.coe_mk, B, finiteVolumeBBFColorChartSumMultilinear_apply]
  simpa only [jetKernelOneStepMajorant_eq, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    one_pow, mul_one, Nat.add_assoc, one_add_one_eq_two, add_assoc] using h

/-- The marked derivative of the full branching series carries one
replacement in the same assembled chart, with the bulk derivative
constant. -/
theorem finiteVolumeBBFColorChartHomogeneous_hasFDerivAt
    (x : FiniteVolumeJetChart Γ) (hx : lam * ‖x‖ ≤ 1) :
    let B := finiteVolumeBBFColorChartHomogeneous (Γ := Γ) (twist := twist)
      (g := g) (U := U) (V := V) (κ := κ) (ρ := ρ) (s := s) (cΓ := cΓ) (lam := lam)
      (ζ := ζ) (htwist := htwist) (ht := ht) (hg := hg) (hU := hU) (hV := hV)
      (hκ := hκ) (hρ := hρ) (hs := hs) (hcΓ := hcΓ) (hlam := hlam) (hgl := hgl)
      (hζ := hζ) (hreserve := hreserve)
    let D := ∑' k, jetKernelOneStepDiagonalDerivative (B k) x
    HasFDerivAt (fun y => ∑' k, B k (fun _ => y)) D x ∧
      ‖D‖ ≤ 4 * lam * ‖x‖ := by
  intro B D
  apply jetKernelOneStep_hasFDerivAt_series_of_operatorBounds B lam hlam _ x hx
  intro k
  unfold B finiteVolumeBBFColorChartHomogeneous
  exact MultilinearMap.mkContinuous_norm_le _ (by
    rw [jetKernelOneStepMajorant_eq]
    positivity) _

/-- The affine bulk subtraction leaves the chart response unchanged.
The linear part accounts for carry and contractions at one vertex.
The nonlinear response comes from the derivative of the actual
assembled branching series above. -/
theorem finiteVolumeBBFColorChart_response_of_linearBound
    (linear : FiniteVolumeJetChart Γ →L[ℂ] FiniteVolumeJetChart Γ)
    (bulkCorrection : FiniteVolumeJetChart Γ)
    (R b : ℝ) (hR : lam * R ≤ 1)
    (hb : ‖linear‖ + 4 * lam * R ≤ Real.exp (b * Real.log 2))
    (x y : FiniteVolumeJetChart Γ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    let B := finiteVolumeBBFColorChartHomogeneous (Γ := Γ) (twist := twist)
      (g := g) (U := U) (V := V) (κ := κ) (ρ := ρ) (s := s) (cΓ := cΓ) (lam := lam)
      (ζ := ζ) (htwist := htwist) (ht := ht) (hg := hg) (hU := hU) (hV := hV)
      (hκ := hκ) (hρ := hρ) (hs := hs) (hcΓ := hcΓ) (hlam := hlam) (hgl := hgl)
      (hζ := hζ) (hreserve := hreserve)
    let F := fun z => linear z + ∑' k, B k (fun _ => z) - bulkCorrection
    ‖F x - F y‖ ≤ Real.exp (b * Real.log 2) * ‖x - y‖ := by
  intro B F
  have hF (z : FiniteVolumeJetChart Γ) (hz : z ∈ Metric.closedBall 0 R) :
      HasFDerivAt F (linear + ∑' k, jetKernelOneStepDiagonalDerivative (B k) z) z ∧
      ‖linear + ∑' k, jetKernelOneStepDiagonalDerivative (B k) z‖ ≤
        Real.exp (b * Real.log 2) := by
    have hzn : ‖z‖ ≤ R := by simpa using hz
    have hsmall := (mul_le_mul_of_nonneg_left hzn hlam.le).trans hR
    obtain ⟨hd, hn⟩ := finiteVolumeBBFColorChartHomogeneous_hasFDerivAt
      (Γ := Γ) (twist := twist) (g := g) (U := U) (V := V)
      (κ := κ) (ρ := ρ) (s := s) (cΓ := cΓ) (lam := lam) (ζ := ζ)
      (htwist := htwist) (ht := ht) (hg := hg) (hU := hU) (hV := hV)
      (hκ := hκ) (hρ := hρ) (hs := hs) (hcΓ := hcΓ) (hlam := hlam) (hgl := hgl)
      (hζ := hζ) (hreserve := hreserve) z hsmall
    refine ⟨(linear.hasFDerivAt.add hd).sub_const _, ?_⟩
    exact (norm_add_le _ _).trans ((add_le_add le_rfl
      (hn.trans (mul_le_mul_of_nonneg_left hzn (by positivity)))).trans hb)
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hF z hz).1.hasFDerivWithinAt) (fun z hz => (hF z hz).2)
    (convex_closedBall (0 : FiniteVolumeJetChart Γ) R) (by simpa using hy) (by simpa using hx)

end Branching

end TiltedIsing.Impl.RG

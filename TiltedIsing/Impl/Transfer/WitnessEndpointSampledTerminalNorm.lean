-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTerminalBudget
public import TiltedIsing.Impl.Transfer.WitnessEndpointTerminalResponseBound
import all TiltedIsing.Impl.Transfer.WitnessEndpointTerminalSiteRows
import all TiltedIsing.Impl.Transfer.WitnessEndpointTerminalRows
import all TiltedIsing.Impl.Transfer.WitnessEndpointCausalChartUnits
import all TiltedIsing.Impl.Transfer.WitnessEndpointShellParity
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTerminalExponential
import TiltedIsing.Impl.Transfer.WitnessLastModeEndpointDegrees
import Mathlib.Tactic

/-! # Uniform terminal readout of sampled marked rows -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The terminal restriction and field scaling send
every balanced representation in the sampled anchored norm to a
rescaled endpoint of size `C * q * N ^ (-3/4)`. The common mode-count,
momentum, shape and scale bounds precede the constant. This estimate
includes the discarded modes used by the terminal Gaussian moment. -/
theorem witnessEndpoint_rescaledTerminalNorm_of_sampledMass
    (b : ℕ) (H lo hi L S : ℝ) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hL : 1 ≤ L) (hS : 0 < S) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
        ∀ {d m : ℕ}, m ≤ b →
        ∀ (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
          (e : Fin m ↪ Fin d) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
          (κ ρ s₀ q : ℝ), 0 ≤ κ → 1 ≤ ρ → 0 < s₀ → s₀ ≤ S → 0 ≤ q →
        ∀ (J : ℕ),
        let s := s₀ / (2 : ℝ) ^ J
        lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
        let Γ := torusFirstStepModePeriodLattice T
        ∀ (anchor : Q[Γ]) (coeff : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (R : Algebra d),
        (∀ i, coeff i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) →
        (∀ l j, |jetMomentumCoordinate (finiteVolumeBBFGridMomentum Γ τ (grid (e l))) j|
          ≤ L * s) →
        let coord (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
          finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2
        (∑ i, witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor
          (i.1.val + 2) (coord i) * ‖coeff i‖) ≤ q * (7 / 3 : ℝ) ^ J →
        let ψ (l : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
          (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2
        let node (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
          ((finiteVolumeBBFSiteWord i).map (fun l => ExteriorAlgebra.ι ℂ (ψ l))).prod
        let restrict := ExteriorAlgebra.map (lastModeGridRestriction e)
        restrict R = restrict (∑ i, coeff i • node i) →
        let c : ℂ := Real.sqrt (T.scale : ℝ)
        let read := ExteriorAlgebra.map ((diracScalarGeneratorMap c id id).comp
          (lastModeGridRestriction e))
        ‖read R‖ ≤ C * q * (T.scale : ℝ) ^ (-(3 / 4 : ℝ)) := by
  classical
  obtain ⟨A, hA, hbound⟩ :=
    terminalMarkedRows_le b H lo hi b (3 / 4) hlo hhi (Nat.cast_nonneg b) (by norm_num)
  refine ⟨A * (L ^ (4 * b) * S ^ (5 / 4 : ℝ)), by positivity, ?_⟩
  intro T hshape d m hm grid e τ κ ρ s₀ q hκ hρ hs₀ hs₀S hq J s hstop htop Γ anchor coeff R
    hcolour hjet coord hmass siteField node restrict hr c read
  obtain ⟨hrows, hbal, hsector⟩ :=
    witnessEndpoint_terminalRows_of_sampledMass Γ grid e τ anchor κ ρ s₀ L q
      hκ hρ hs₀ hL J coeff hcolour hmass
  let I (k : Fin m) := {i : FiniteVolumeBBFSiteWordIndex Γ d //
    i.1.val + 2 = 2 * (k.val + 1) ∧ coeff i ≠ 0}
  let K (k : Fin m) (i : I k) := coeff i.val
  let α (k : Fin m) (i : I k) (j : Fin (2 * (k.val + 1))) :=
    (coord i.val (Fin.cast i.property.1.symm j)).1
  let x (k : Fin m) (i : I k) (j : Fin (2 * (k.val + 1))) :=
    (coord i.val (Fin.cast i.property.1.symm j)).2
  let ψ k (i : I k) j := siteField (α k i j, x k i j)
  have hs : 0 < s := div_pos hs₀ (by positivity)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let r := Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)
  let V : ℂ := Fintype.card Q[Γ]
  let G : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m :=
    firstStepGaussianLinearGeneratorMap
      (fun j i => if e i = j then V * (r : ℂ) else 0)
      (fun j i => if e i = j then (r : ℂ) else 0)
  let weight k i j := (L * s) ^ (α k i j).2.order
  have hpos k i j : 0 < weight k i j := pow_pos (mul_pos hL₀ hs) _
  let K' k i := ((∏ j, (weight k i j : ℂ))) * K k i
  let field k i j := (weight k i j : ℂ)⁻¹ • G (ψ k i j)
  have hrepr : read R = ∑ k, ∑ i, K' k i •
      ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (field k i) := by
    dsimp only [read, restrict] at hr hrows ⊢
    rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hr, hrows,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    rw [terminalSiteWord_eq T Γ (witnessLastMode_card_modeQuotient T) grid e τ
      (α k i) (x k i) (hbal k i)]
    have hfield (j : Fin (2 * (k.val + 1))) :
        G (ψ k i j) = (weight k i j : ℂ) • field k i j := by
      simp only [field, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos k i j).ne'),
        one_smul]
    rw [funext hfield, AlternatingMap.map_smul_univ, smul_smul]
    dsimp only [K', K]
    rw [mul_comm (coeff i.val)]
  have hfields k i j : (∑ a, ‖field k i j a‖) ≤ (b : ℝ) * r := by
    have hcap (l : Fin m) :
        ‖jetLegMultiplier (α k i j).1 (α k i j).2
          (finiteVolumeBBFGridMomentum Γ τ (grid (e l)))‖ ≤ weight k i j :=
      jetLegMultiplier_norm_le_of_coordinates _ _ _ _ (hjet l)
    have hmassField := terminalSiteField_mass Γ grid e τ (α k i j).1 (α k i j).2 (x k i j)
      r (weight k i j) (Real.sqrt_nonneg _) (hpos k i j).le hcap
    simp only [field, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hpos k i j), ← Finset.mul_sum]
    calc
      _ ≤ (weight k i j)⁻¹ * ((m : ℝ) * weight k i j * r) :=
        mul_le_mul_of_nonneg_left hmassField (by positivity)
      _ = (m : ℝ) * r := by field_simp [(hpos k i j).ne']
      _ ≤ _ := by gcongr
  let Cmass := L ^ (4 * b) * S ^ (5 / 4 : ℝ)
  have hcap : L ^ (4 * m) * s₀ ^ (5 / 4 : ℝ) ≤ Cmass := by
    exact mul_le_mul (pow_le_pow_right₀ hL (by omega))
      (Real.rpow_le_rpow hs₀.le hs₀S (by norm_num)) (by positivity) (by positivity)
  have hmass' (k : Fin m) :
      (∑ i, ‖K' k i‖) ≤ (Cmass * q) * s ^ (3 / 4 - ((k.val : ℝ) + 1)) := by
    have hweight (i : I k) : ‖K' k i‖ = ‖K k i‖ * (L * s) ^ jetWordOrder (α k i) := by
      simp only [K', norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hpos k i _)]
      rw [mul_comm, jetWordOrder]
      simp only [weight, Finset.prod_pow_eq_pow_sum]
    simp only [hweight]
    exact (hsector k).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcap hq) (by positivity))
  rw [hrepr]
  calc
    _ ≤ A * (Cmass * q) * (T.scale : ℝ) ^ (-(3 / 4 : ℝ)) :=
      hbound T s (Cmass * q) hshape hstop htop (by dsimp [Cmass]; positivity)
        m hm I K' field hfields hmass'
    _ = _ := by dsimp [Cmass]; ring

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The sampled stop supplies the already accumulated
scalar and the balanced site rows of its scalar-free marked history.
Use the same unmarked terminal chart for the scalar correction and the
centered degree-two/four response. The inverse is that of the terminal
partial moment, whose scalar is nonzero by the small-chart estimate.
The constants precede the torus, twist, anchor and insertion. -/
theorem witnessEndpoint_stoppedResponse_of_sampledMass
    (b : ℕ) (B H lo hi L sMin sMax Cscalar : ℝ) (hB : 0 ≤ B)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hL : 1 ≤ L)
    (hsMin : 0 < sMin) (hsMax : 0 < sMax) (hCscalar : 0 ≤ Cscalar) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → ∀ {d m : ℕ}, m ≤ b →
        ∀ (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
          (e : Fin (m + 2) ↪ Fin d) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
          (κ ρ s₀ q : ℝ), 0 ≤ κ → 1 ≤ ρ → sMin ≤ s₀ → s₀ ≤ sMax → 0 ≤ q →
        ∀ (J : ℕ),
        let s := s₀ / (2 : ℝ) ^ J
        lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
        ∀ (shell : ℕ → Matrix (Fin d) (Fin d) ℂ)
          (f : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
          (A : ℕ → Algebra d) (Z₀ Q₀ Y : Algebra d)
          (v : Fin d → ℂ) (active : Finset (Fin d)) (g : Fin m → ℂ),
        let c : ℂ := Real.sqrt (T.scale : ℝ)
        (∀ i, i ∉ Set.range (e ∘ Fin.castAdd 2) → v i = 0) →
        (∀ i, i ∉ active → v i = 0) →
        (∀ i, ‖g i‖ ≤ B) →
        (∀ i, c ^ 2 * g i = v (e (Fin.castAdd 2 i))) →
        (∀ i : Fin 2, e (Fin.natAdd m i) ∈ active) →
        IsNilpotent Y → GrassmannEven Y →
        let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
        let read := ExteriorAlgebra.map ((diracScalarGeneratorMap c id id).comp
          (lastModeGridRestriction e))
        let R := E (witnessEndpointScalarFreeHistory shell (fun _ => LinearMap.id) f A Z₀ Q₀ J)
        let a := grassmannScalarPart d
          (witnessEndpointShellHistory shell (fun _ => LinearMap.id) f A Z₀ Q₀ J)
        ‖read Y‖ < η → GrassmannEven R → ‖a‖ ≤ Cscalar * q →
        (∀ l j, |jetMomentumCoordinate (finiteVolumeBBFGridMomentum
          (torusFirstStepModePeriodLattice T) τ (grid (e l))) j| ≤ L * s) →
        let Γ := torusFirstStepModePeriodLattice T
        ∀ (anchor : Q[Γ]) (coeff : FiniteVolumeBBFSiteWordIndex Γ d → ℂ),
        (∀ i, coeff i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) →
        (∑ i, witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor (i.1.val + 2)
          (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) * ‖coeff i‖) ≤
            (q / s₀ ^ 2) * (7 / 3 : ℝ) ^ J →
        let node (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
          ((finiteVolumeBBFSiteWord i).map (fun l => ExteriorAlgebra.ι ℂ
            (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
              l.1.1 l.1.2 l.2))).prod
        let restrict := ExteriorAlgebra.map (lastModeGridRestriction e)
        restrict R = restrict (∑ i, coeff i • node i) →
        let moment := finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id
          (c • lastModeGridRestriction (e ∘ Fin.natAdd m))
        let U := moment (IsNilpotent.exp Y)
        let P := Ring.inverse U * moment (E (IsNilpotent.exp Y) * R)
        let aStop := a + grassmannScalarPart 2 P
        let remainder := P - grassmannScalarPart 2 P • 1
        IsUnit U ∧ ‖aStop‖ ≤ C * q ∧
          witnessLastModeAlgebraMass remainder ≤ C * q * (T.scale : ℝ) ^ (-(1 / 2 : ℝ)) ∧
          ∀ I : Finset (Fin 4), (monomialBasis 2).coord I remainder ≠ 0 → I.card = 2 ∨ I.card = 4 := by
  obtain ⟨K, hK, hrows⟩ := witnessEndpoint_rescaledTerminalNorm_of_sampledMass
    (b + 2) H lo hi L sMax hlo hhi hL hsMax
  obtain ⟨ηr, D, hηr, hD, hresponse⟩ := witnessEndpoint_terminalChartResponse_le_of_rescaledEndpoint b B hB
  obtain ⟨ηu, _, hηu, _, hunit⟩ := witnessEndpoint_terminalExponential_of_rescaledChart b B hB
  let K' := K / sMin ^ 2
  have hK' : 0 ≤ K' := div_nonneg hK (sq_nonneg _)
  let C := 1 + Cscalar + D * K'
  refine ⟨min ηr ηu, C, lt_min hηr hηu, by dsimp [C]; positivity, ?_⟩
  intro T hshape d m hm grid e τ κ ρ s₀ q hκ hρ hs₀min hs₀max hq J s hlo' hhi'
    shell f A Z₀ Q₀ Y v active g c hv hvactive hg hgscale hselected hnil hY
    E read R a hsmall hR ha hjet Γ anchor coeff hbal hmass node restrict hrepr moment U P aStop remainder
  have hs₀ : 0 < s₀ := hsMin.trans_le hs₀min
  have hN : (1 : ℝ) ≤ T.scale := by exact_mod_cast T.scale.pos
  have hfactor : K * (q / s₀ ^ 2) ≤ K' * q := by
    dsimp only [K']
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hK hq) (sq_pos_of_pos hsMin)
      (pow_le_pow_left₀ hsMin.le hs₀min 2)
  have hread : ‖read R‖ ≤ K' * q * (T.scale : ℝ) ^ (-(3 / 4 : ℝ)) :=
    (hrows T hshape (Nat.add_le_add_right hm 2) grid e τ κ ρ s₀ (q / s₀ ^ 2) hκ hρ
      hs₀ hs₀max (div_nonneg hq (sq_nonneg _)) J hlo' hhi' anchor coeff R hbal hjet hmass hrepr).trans
      (mul_le_mul_of_nonneg_right hfactor (by positivity))
  obtain ⟨haStop, hrem⟩ := (hresponse hm e v active c g Y hv hvactive hg hgscale hselected hnil
    shell f A Z₀ Q₀ J (hsmall.trans_le (min_le_left _ _))).2 q T.scale (3 / 4) Cscalar K'
      hq hN (by norm_num) hK' ha hread
  have hUeven : GrassmannEven (IsNilpotent.exp Y) := by
    rw [grassmannEven_iff_parityMap, IsNilpotent.map_exp hnil,
      (grassmannEven_iff_parityMap _).mp hY]
  have hUEven : GrassmannEven U := endpoint_shellParity_fixed _ _ _ _ hUeven
  have hU : IsUnit U := witnessEndpoint_even_isUnit_of_scalar_ne_zero _ hUEven
    (hunit hm e v c g Y hv hg hgscale hnil hY (hsmall.trans_le (min_le_right _ _))).1
  have hUndo : GrassmannEven (Ring.inverse U) := by
    rw [grassmannEven_iff_parityMap, hU.map_ringInverse (parityMap _),
      (grassmannEven_iff_parityMap _).mp hUEven]
  have hEY : GrassmannEven (E (IsNilpotent.exp Y)) := by
    rw [grassmannEven_iff_parityMap, show E = ExteriorAlgebra.map
      (finiteVolumeActiveModeProjection active) from rfl, parityMap_exteriorMap,
      (grassmannEven_iff_parityMap _).mp hUeven]
  have hPeven : GrassmannEven P := hUndo.mul (endpoint_shellParity_fixed _ _ _ _ (hEY.mul hR))
  have hC : Cscalar + D * K' ≤ C := by dsimp only [C]; linarith
  have hpower : (T.scale : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (T.scale : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  refine ⟨hU, haStop.trans (mul_le_mul_of_nonneg_right hC hq), ?_, ?_⟩
  · exact hrem.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hq)
      hpower (by positivity) (by dsimp [C]; positivity))
  · simpa only [remainder, ExteriorAlgebra.map_id, AlgHom.id_apply] using
      (witnessLastMode_endpointReadout_degrees LinearMap.id P hPeven).2

end TiltedIsing.Impl.Transfer

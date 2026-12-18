-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryQuarticMesh
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtKinetic
import TiltedIsing.Impl.Reference.PositionQuarticContactPrice
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import TiltedIsing.Impl.Reference.PositionKineticBranchSum

/-! # Summing the signed auxiliary quartic and removing its mesh error -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- A common engineering price on the retained cuts sums their signed
quartic limits and makes the actual auxiliary quartic mesh error vanish. -/
theorem finiteWindowOrdinary_quartic_tendsto_of_maskedRows_and_cutLimits
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (V : {S : ℝ // 0 < S} → ∀ y : SectorWord 0, VM y.1 0)
    (hRows : ∀ᶠ S : {B : ℝ // 0 < B} in comap Subtype.val atTop,
      let wS : Window := ⟨w.D,S.val,S.property,w.M⟩
      let c := packet7InitialRadius w.D
      let Q := nativeReceivingLowModeProjection c S.val j
      let X := gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) S.val (zAt w g j) (ordinary w g j S.val)
      let term (p : SelectedScalarInputWord) : Alg (irDim c S.val) :=
        finiteWindowTransferWord wS (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          Fin.elim0 (V S ⟨p.1.val,p.2,Fin.elim0⟩)
      ∀ k : Finset (Fin (4 * irDim c S.val)),
        HasSum (fun p => (basis (irDim c S.val)).coord k (Q (term p)))
          ((basis (irDim c S.val)).coord k (Q X)))
    (hScalar : ∀ᶠ S : ℝ in atTop, scalarPart (ordinary w g j S) = 0)
    (hVac : VacLog w g j)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (hE : (∑' p, E p) ≠ ⊤)
    (v : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ) :
    let Q := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let R := ((2 : ℝ)^j)⁻¹
    let Rpos : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let Side := {S : ℝ // 0 < S}
    let l : Filter Side := comap Subtype.val atTop
    let T (S : Side) := c/2*S.val
    let Tpos (S : Side) : 0 < T S := mul_pos (packet7InitialRadius_half_pos w.D) S.property
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let U (S : Side) := finiteWindowOrdinaryAsPlaneWords (V S)
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : I) := fun k => selectedPlaneDirections ∘ (p.2.1 k).2
    let row (S : Side) (p : I) :=
      letI : Fact (0 < T S) := ⟨Tpos S⟩
      finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D (zAt w g j) j S.val) (U S) p.2
    let a := ρ * Real.sqrt (1/2)
    let mass (S : Side) (p : I) :=
      letI : Fact (0 < R*T S) := ⟨mul_pos Rpos (Tpos S)⟩
      nativeJetMass (T S) κ a R R ((K p).directions (dirs p)) (row S p)
    let contact (S : Side) (p : I) :=
      letI : Fact (0 < T S) := ⟨Tpos S⟩
      letI : Fact (0 < R*T S) := ⟨mul_pos Rpos (Tpos S)⟩
      nativePositionContactAmplitude ((K p).trim (dirs p) (nativePositionSourceDegree_le 0))
        (nativePositionTrimGeometryT (T S) R Rpos) (K p).colors 1 (row S p) (.inr nativePositionLocalQuarticColors)
    (∀ᶠ S in l, (∀ y : SelectedScalarInputWord, IsFiniteMeasure (U S y.1.val 0 y.2 Fin.elim0).variation) ∧
      ∀ p, mass S p ≤ E p) →
    (∀ p, Tendsto (fun S => contact S p) l (𝓝 (v p))) →
    Tendsto (fun S : Side => (finiteLocalValues c S.val (ordinary w g (j+1) S.val)).quartic)
      l (𝓝 ((Q.sqrtDisc : ℂ)^2 * ∑' p, v p)) := by
  intro Q c R hR Side l T Tpos I U K dirs row a mass contact hMass hLimit
  have ha : 0 < a := mul_pos hρ (Real.sqrt_pos.2 (by norm_num))
  let e : I → ℝ≥0∞ := fun p => 24 * ENNReal.ofReal (a^4)⁻¹ * E p
  have he : (∑' p, e p) ≠ ⊤ := by
    simp only [e, ENNReal.tsum_mul_left]
    finiteness
  have hBound : ∀ᶠ S in l, ∀ p, ‖contact S p‖ₑ ≤ e p := by
    filter_upwards [hMass] with S ⟨_, hPoint⟩ p
    letI : Fact (0 < T S) := ⟨Tpos S⟩
    letI : Fact (0 < R*T S) := ⟨mul_pos hR (Tpos S)⟩
    letI : Fact (0 < (R/2)*T S) := ⟨mul_pos (half_pos hR) (Tpos S)⟩
    have h := nativePositionQuarticContactT_enorm_le_engineeringMass
      ((K p).trim (dirs p) (nativePositionSourceDegree_le 0))
      (T S) κ R a hR hκ ha (K p).colors (row S p)
    refine h.trans (mul_le_mul' le_rfl ?_)
    have hSmul (x : Pos (K p).degree 0) : (fun i => R • x i) = R • x := by
      funext i
      rfl
    simpa only [mass, nativeJetMass, add_zero, mul_pow, hSmul] using hPoint p
  have hSum := (tendsto_tsum_of_enorm_le_envelope contact v e he hBound hLimit).const_mul
    ((Q.sqrtDisc : ℂ)^2)
  let read (S : Side) := (finiteLocalValues c S.val (ordinary w g (j+1) S.val)).quartic
  let E₀ : ℝ≥0∞ := 4 * ∑' p, E p
  have hE₀ : E₀ ≠ ⊤ := by dsimp only [E₀]; finiteness
  have hi : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  have hLarge : Tendsto T l atTop := hi.const_mul_atTop (packet7InitialRadius_half_pos w.D)
  have hFine := (tendsto_const_nhds (x := Real.pi)).div_atTop hLarge
  let C := Q.sqrtDisc^2 * (8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) + 2 * Real.pi) / (R*ρ^4)
  have hMajorant : Tendsto (fun S : Side => ENNReal.ofReal (C / T S) * E₀) l (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := C)).div_atTop hLarge)
    rw [ENNReal.ofReal_zero] at h
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const h (Or.inr hE₀)
  have hError : Tendsto (fun S => read S - (Q.sqrtDisc : ℂ)^2 * ∑' p, contact S p) l (𝓝 0) := by
    apply tendsto_zero_iff_enorm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajorant
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hMass, hRows, hi.eventually hScalar, hi.eventually hVac,
      hFine.eventually (Iic_mem_nhds (half_pos hR)),
      hi.eventually (eventually_ge_atTop ((2*Real.pi/c) * 2^(j+1)))]
      with S ⟨hFin, hPrice⟩ hRead hZero hLog hFineS hSize
    letI : Fact (0 < T S) := ⟨Tpos S⟩
    letI : Fact (0 < R*T S) := ⟨mul_pos hR (Tpos S)⟩
    obtain ⟨hMode,hLow⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
      (packet7InitialRadius_pos w.D) S.property (j+1) hSize (0,0) (by simp)
    have hMassS : (∑' p, mass S p) < ⊤ := (ENNReal.tsum_le_tsum hPrice).trans_lt hE.lt_top
    have hMesh := (finiteWindowOrdinary_quartic_meshError_of_auxiliaryGroupedCuts
      w g S.val S.property j κ ρ hκ hρ (U S) hFin hFineS hMode hLow hRead hZero hLog hMassS).2
    have hScale : Q.sqrtDisc^2 * ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) + 2 * Real.pi) /
        (T S*R*ρ^4)) = C / T S := by
      dsimp only [C]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    refine hMesh.trans ?_
    change ENNReal.ofReal (Q.sqrtDisc^2 * ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) +
      2 * Real.pi) / (T S*R*ρ^4))) * (4 * ∑' p, mass S p) ≤ _
    rw [hScale]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hPrice))
  simpa only [sub_add_cancel, zero_add] using hError.add hSum

/-- A common engineering price on the retained cuts sums their signed
quartic limits and makes the actual auxiliary quartic mesh error vanish. -/
theorem finiteWindowOrdinary_quartic_tendsto_of_signedCuts_and_mass
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (V : {S : ℝ // 0 < S} → ∀ y : SectorWord 0, VM y.1 0)
    (t : ℝ≥0∞) (hRows : ∀ᶠ S in comap Subtype.val atTop, RowsAt w g κ ρ j S.val S.property t t (V S))
    (hScalar : ∀ᶠ S : ℝ in atTop, scalarPart (ordinary w g j S) = 0)
    (hVac : VacLog w g j)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (hE : (∑' p, E p) ≠ ⊤)
    (v : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ) :
    let Q := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let R := ((2 : ℝ)^j)⁻¹
    let Rpos : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let Side := {S : ℝ // 0 < S}
    let l : Filter Side := comap Subtype.val atTop
    let T (S : Side) := c/2*S.val
    let Tpos (S : Side) : 0 < T S := mul_pos (packet7InitialRadius_half_pos w.D) S.property
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let U (S : Side) := finiteWindowOrdinaryAsPlaneWords (V S)
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : I) := fun k => selectedPlaneDirections ∘ (p.2.1 k).2
    let row (S : Side) (p : I) :=
      letI : Fact (0 < T S) := ⟨Tpos S⟩
      finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D (zAt w g j) j S.val) (U S) p.2
    let a := ρ * Real.sqrt (1/2)
    let mass (S : Side) (p : I) :=
      letI : Fact (0 < R*T S) := ⟨mul_pos Rpos (Tpos S)⟩
      nativeJetMass (T S) κ a R R ((K p).directions (dirs p)) (row S p)
    let contact (S : Side) (p : I) :=
      letI : Fact (0 < T S) := ⟨Tpos S⟩
      letI : Fact (0 < R*T S) := ⟨mul_pos Rpos (Tpos S)⟩
      nativePositionContactAmplitude ((K p).trim (dirs p) (nativePositionSourceDegree_le 0))
        (nativePositionTrimGeometryT (T S) R Rpos) (K p).colors 1 (row S p) (.inr nativePositionLocalQuarticColors)
    (∀ᶠ S in l, (∀ y : SelectedScalarInputWord, IsFiniteMeasure (U S y.1.val 0 y.2 Fin.elim0).variation) ∧
      ∀ p, mass S p ≤ E p) →
    (∀ p, Tendsto (fun S => contact S p) l (𝓝 (v p))) →
    Tendsto (fun S : Side => (finiteLocalValues c S.val (ordinary w g (j+1) S.val)).quartic)
      l (𝓝 ((Q.sqrtDisc : ℂ)^2 * ∑' p, v p)) := by
  apply finiteWindowOrdinary_quartic_tendsto_of_maskedRows_and_cutLimits w g j κ ρ hκ hρ V ?_ hScalar hVac E hE v
  exact hRows.mono fun _ h => h.2.2.2.2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

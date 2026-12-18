-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryQuadraticMesh
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.Reference.PositionKineticContactSharp
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import TiltedIsing.Impl.Reference.PositionKineticBranchSum

/-! # Summing the signed auxiliary quadratic and removing its mesh error -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- A common engineering price on the retained cuts sums their signed
quadratic limits and makes the actual auxiliary quadratic mesh error vanish. -/
theorem finiteWindowOrdinary_quadratic_tendsto_of_maskedRows_and_cutLimits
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
    (v : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ) (ω : ℤˣ) (axis : Option (Fin 2)) :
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
    let lab : NativePositionLocalLabel 0 :=
      .inl (nativePositionLocalPairColors (decide (ω = 1)), axis.map fun i => (1,i))
    let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
      else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
    let contact (S : Side) (p : I) :=
      letI : Fact (0 < T S) := ⟨Tpos S⟩
      letI : Fact (0 < R*T S) := ⟨mul_pos Rpos (Tpos S)⟩
      nativePositionContactAmplitude ((K p).trim (dirs p) (nativePositionSourceDegree_le 0))
        (nativePositionTrimGeometryT (T S) R Rpos) (K p).colors 1 (row S p) lab
    (∀ᶠ S in l, (∀ y : SelectedScalarInputWord, IsFiniteMeasure (U S y.1.val 0 y.2 Fin.elim0).variation) ∧
      ∀ p, mass S p ≤ E p) →
    (∀ p, Tendsto (fun S => contact S p) l (𝓝 (v p))) →
    Tendsto (fun S : Side => nativePositionQuadraticMeshRead c S.val ω axis
      (ordinary w g (j+1) S.val)) l (𝓝 (J * ∑' p, v p)) := by
  intro Q c R hR Side l T Tpos I U K dirs row a mass lab J contact hMass hLimit
  have ha : 0 < a := mul_pos hρ (Real.sqrt_pos.2 (by norm_num))
  let e : I → ℝ≥0∞ := fun p => 72 * ENNReal.ofReal ((a^2)⁻¹) * E p
  have he : (∑' p, e p) ≠ ⊤ := by
    simp only [e, ENNReal.tsum_mul_left]
    finiteness
  have hR1 : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hBound : ∀ᶠ S in l, ∀ p, ‖contact S p‖ₑ ≤ e p := by
    filter_upwards [hMass] with S ⟨_, hPoint⟩ p
    letI : Fact (0 < T S) := ⟨Tpos S⟩
    letI : Fact (0 < R*T S) := ⟨mul_pos hR (Tpos S)⟩
    letI : Fact (0 < (R/2)*T S) := ⟨mul_pos (half_pos hR) (Tpos S)⟩
    have h : ‖contact S p‖ₑ ≤ (72 * ENNReal.ofReal ((a^2)⁻¹)) * mass S p :=
      finiteWindowQuadraticContact_enorm_le_engineeringMass
        ((K p).trim (dirs p) (nativePositionSourceDegree_le 0)) (T S) κ R a hR hR1 hκ ha
        (K p).colors (row S p) lab rfl
    exact h.trans (mul_le_mul' le_rfl (hPoint p))
  have hSum := (tendsto_tsum_of_enorm_le_envelope contact v e he hBound hLimit).const_mul J
  let read (S : Side) := nativePositionQuadraticMeshRead c S.val ω axis (ordinary w g (j+1) S.val)
  let E₀ : ℝ≥0∞ := 4 * ∑' p, E p
  have hE₀ : E₀ ≠ ⊤ := by dsimp only [E₀]; finiteness
  have hi : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  have hLarge : Tendsto T l atTop := hi.const_mul_atTop (packet7InitialRadius_half_pos w.D)
  have hFine := (tendsto_const_nhds (x := Real.pi)).div_atTop hLarge
  let C := Q.sqrtDisc * (2 * Real.pi / ((R/2)*ρ^2))
  let K₀ : ℝ≥0∞ := (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * E₀
  have hK₀ : K₀ ≠ ⊤ := by dsimp only [K₀]; finiteness
  have hMajorant : Tendsto (fun S : Side => ENNReal.ofReal (C / T S) * K₀) l (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := C)).div_atTop hLarge)
    rw [ENNReal.ofReal_zero] at h
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const h (Or.inr hK₀)
  have hError : Tendsto (fun S => read S - J * ∑' p, contact S p) l (𝓝 0) := by
    apply tendsto_zero_iff_enorm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajorant
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hMass, hRows, hi.eventually hScalar, hi.eventually hVac,
      hFine.eventually (Iic_mem_nhds (half_pos (half_pos hR))),
      hi.eventually (eventually_ge_atTop ((2*Real.pi/c) * 2^(j+1))),
      hi.eventually (eventually_ge_atTop Real.pi)]
      with S ⟨hFin, hPrice⟩ hRead hZero hLog hFineS hSize hPeriod
    letI : Fact (0 < T S) := ⟨Tpos S⟩
    letI : Fact (0 < R*T S) := ⟨mul_pos hR (Tpos S)⟩
    have hMode (n) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
        ∃ hm : n ∈ irModes c S.val, irEquiv c S.val (⟨n,hm⟩,ω) ∈ lowShellModes c S.val (j+1) := by
      obtain ⟨hm, hLow⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
        (packet7InitialRadius_pos w.D) S.property (j+1) hSize n
        (by simpa only [Finset.insert_comm] using hn)
      exact ⟨hm, hLow ω⟩
    have hMassS : (∑' p, mass S p) < ⊤ := (ENNReal.tsum_le_tsum hPrice).trans_lt hE.lt_top
    letI : Fact (0 < (R/2)*T S) := ⟨mul_pos (half_pos hR) (Tpos S)⟩
    let A : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
    let mesh (p : I) := nativePositionQuadraticMeshRead c S.val ω axis
      (nativeSuccessorPairedJetWord c S.val (T S) A (K p).colors ((K p).directions (dirs p)) (row S p))
    let aux : Window := ⟨w.D,S.val,S.property,w.M⟩
    let transfer (p : I) := nativePositionQuadraticMeshRead c S.val ω axis
      (finiteWindowTransferWord aux (K p).colors ((K p).directions (dirs p)) Fin.elim0 (row S p))
    have hMeshRead : HasSum transfer (read S) :=
      finiteWindowOrdinary_quadratic_hasSum_of_auxiliaryGroupedCuts
        w g S.val S.property j κ a hκ.le ha (U S) hFin ω axis hMode
        hRead hZero hLog hMassS
    have hTransfer : transfer = mesh := by
      funext p
      dsimp only [transfer]
      rw [show (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 from Subsingleton.elim _ _,
        finiteWindowTransferWord_zeroTransfer_eq_paired]
    rw [hTransfer] at hMeshRead
    have hMesh := (finiteWindowQuadraticMesh_tsum_error_le_of_engineeringMass w.D S.property
      (j+1) κ ρ R hκ hρ hR hR1 hFineS hPeriod ω axis hMode
      (fun p => (K p).degree) (fun p => (K p).degree_even) (fun p => (K p).degree_pos)
      (fun p => (K p).colors) (fun p => (K p).directions (dirs p))
      (fun p => (K p).trim (dirs p) (nativePositionSourceDegree_le 0)) (row S)
      (read S) hMeshRead hMassS).2
    have hScale : Q.sqrtDisc * (2 * Real.pi / (T S*(R/2)*ρ^2)) = C / T S := by
      dsimp only [C]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    refine hMesh.trans ?_
    change ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T S*(R/2)*ρ^2))) *
      (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * (4 * ∑' p, mass S p) ≤ _
    rw [hScale, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hPrice)))
  simpa only [sub_add_cancel, zero_add] using hError.add hSum

/-- At positive depth the prepared rows supply the signed masked read. -/
theorem finiteWindowOrdinary_quadratic_tendsto_of_signedCuts_and_mass
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (V : {S : ℝ // 0 < S} → ∀ y : SectorWord 0, VM y.1 0)
    (t : ℝ≥0∞) (hRows : ∀ᶠ S : {B : ℝ // 0 < B} in comap Subtype.val atTop, RowsAt w g κ ρ j S.val S.property t t (V S))
    (hScalar : ∀ᶠ S : ℝ in atTop, scalarPart (ordinary w g j S) = 0)
    (hVac : VacLog w g j)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (hE : (∑' p, E p) ≠ ⊤)
    (v : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ) (ω : ℤˣ) (axis : Option (Fin 2)) :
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
    let lab : NativePositionLocalLabel 0 :=
      .inl (nativePositionLocalPairColors (decide (ω = 1)), axis.map fun i => (1,i))
    let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
      else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
    let contact (S : Side) (p : I) :=
      letI : Fact (0 < T S) := ⟨Tpos S⟩
      letI : Fact (0 < R*T S) := ⟨mul_pos Rpos (Tpos S)⟩
      nativePositionContactAmplitude ((K p).trim (dirs p) (nativePositionSourceDegree_le 0))
        (nativePositionTrimGeometryT (T S) R Rpos) (K p).colors 1 (row S p) lab
    (∀ᶠ S in l, (∀ y : SelectedScalarInputWord, IsFiniteMeasure (U S y.1.val 0 y.2 Fin.elim0).variation) ∧
      ∀ p, mass S p ≤ E p) →
    (∀ p, Tendsto (fun S => contact S p) l (𝓝 (v p))) →
    Tendsto (fun S : Side => nativePositionQuadraticMeshRead c S.val ω axis
      (ordinary w g (j+1) S.val)) l (𝓝 (J * ∑' p, v p)) := by
  exact finiteWindowOrdinary_quadratic_tendsto_of_maskedRows_and_cutLimits w g j κ ρ hκ hρ V
    (hRows.mono fun _ h => h.2.2.2.2) hScalar hVac E hE v ω axis

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

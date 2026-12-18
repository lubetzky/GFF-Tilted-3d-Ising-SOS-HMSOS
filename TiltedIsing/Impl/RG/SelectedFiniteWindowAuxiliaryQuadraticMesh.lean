-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedCoord
public import TiltedIsing.Impl.Reference.PositionQuadraticMeshRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import TiltedIsing.Impl.RG.SelectedFiniteWindowStoppedWindingBudget
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import TiltedIsing.Impl.Reference.PositionQuadraticMeshError
import TiltedIsing.Impl.Reference.PositionKineticContactSharp
import TiltedIsing.Impl.Reference.PositionKineticBranchSum

/-! # Signed quadratic meshes of the finite-window ordinary successor -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open PlaneContract

/-- The grouped auxiliary cuts read all diagonal quadratic meshes of the
actual successor. The evaluation period varies while the incoming ratio
continues to come from the same finite window. -/
theorem finiteWindowOrdinary_quadratic_hasSum_of_auxiliaryGroupedCuts
    (w : Window) (g B : ℝ) (hB : 0 < B) (j : ℕ) (κ ρ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (U : SelectedPlaneWords) (hU : ∀ y : SelectedScalarInputWord,
      IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation)
    (ω : ℤˣ) (axis : Option (Fin 2)) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*B
    let R := ((2 : ℝ)^j)⁻¹
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let z := zAt w g j
    let Q := nativeReceivingLowModeProjection c B j
    let X := gmt20NativeShellInput P c B z (ordinary w g j B)
    let C := P.shellCovariance c B j z
    let Y (y : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2) Fin.elim0
        (U y.1.val 0 y.2 Fin.elim0)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let d (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let ν (p : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U p.2
    let cut (p : I) := finiteWindowTransferWord aux (K p).colors (d p) Fin.elim0 (ν p)
    (∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c B, irEquiv c B (⟨n,hn⟩,ω) ∈ lowShellModes c B (j+1)) →
    (∀ u, HasSum (fun y => (basis _).coord u (Q (Y y))) ((basis _).coord u (Q X))) →
    scalarPart (ordinary w g j B) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    nativeJetFamilyMass (fun p => (K p).degree) T κ ρ R R d ν < ⊤ →
    HasSum (fun p => nativePositionQuadraticMeshRead c B ω axis (cut p))
      (nativePositionQuadraticMeshRead c B ω axis (ordinary w g (j+1) B)) := by
  classical
  intro c P T R aux z Q X C Y I K d ν cut hMode hY hScalar hVac hMass
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
  letI (p : I) : IsFiniteMeasure (ν p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR (K p).degree_pos _ _
      ((ENNReal.le_tsum p).trans_lt hMass)
  have hDirs (p : I) (k : Fin (K p).degree) : (d p k).length ≤ 2 :=
    selectedPlaneDirections_length_le_two _
  have hCut (p : I) : cut p =
      nativeSuccessorPairedJetWord c B T a (K p).colors (d p) (ν p) := by
    dsimp only [cut]
    rw [show (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 from Subsingleton.elim _ _,
      finiteWindowTransferWord_zeroTransfer_eq_paired]
  have hProbe (n : ℤ × ℤ)
      (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      HasSum (fun p => nativeSourceProbe c B n ω ω (cut p))
        (nativeSourceProbe c B n ω ω (ordinary w g (j+1) B)) := by
    obtain ⟨hm, hLow⟩ := hMode n hn
    let p := irEquiv c B (⟨n,hm⟩,ω)
    let u := ({phiIdx p true, phiIdx p false} : Finset (Fin (4*irDim c B)))
    have hu : u.Nonempty := ⟨phiIdx p true, Finset.mem_insert_self _ _⟩
    have hMask (Z : Alg (irDim c B)) :
        (basis _).coord u (nativeReceivingLowModeProjection c B (j+1) Z) =
          (basis _).coord u Z := by
      have hBlock (i) (hi : i ∈ u) : blockMode i ∈ lowShellModes c B (j+1) := by
        simp only [u, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simpa only [blockMode_phi] using hLow
      rw [nativeReceivingLowModeProjection_eq]
      simp only [Module.Basis.coord_apply, repr_torus]
      rw [Finset.prod_eq_one (fun i hi => ite_eq_left (hBlock i hi)), one_mul]
    have hAbs := (summable_norm_nativeSuccessorPairedJetCoord_of_mass
      (fun p => (K p).degree) c B T κ ρ R R hκ hρ hR a u hu
      (fun p => (K p).colors) d hDirs ν hMass).of_norm
    have hCutAbs : Summable (fun p => (basis _).coord u (cut p)) := by
      refine hAbs.congr fun p => ?_
      rw [hCut p, coord_nativeSuccessorPairedJetWord]
    have hCoord := finiteWindowOrdinary_rawCoord_hasSum_of_auxiliaryGroupedCuts w g B hB j U hU u hu
      (nativeCenteredRetainedTranslation_phiPair_neutral c B T p) hMask hY hScalar hVac hCutAbs
    simpa only [nativeSourceProbe, dite_eq_left hm, LinearMap.smul_apply, smul_eq_mul, p, u] using
      hCoord.mul_left ((B : ℂ)^2 * (if phiIdx p true < phiIdx p false then 1 else -1))
  have h00 := hProbe (0,0) (by simp)
  have h01 := hProbe (0,-1) (by simp)
  have h10 := hProbe (-1,0) (by simp)
  have h11 := hProbe (-1,-1) (by simp)
  rcases axis with _ | axis
  · simpa only [nativePositionQuadraticMeshRead, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.add_apply] using (((h00.add h10).add h01).add h11).mul_left (1/4 : ℂ)
  · fin_cases axis
    · simpa [nativePositionQuadraticMeshRead] using
        (((h00.sub h10).add h01).sub h11).mul_left ((B : ℂ) / (4 * Real.pi))
    · simpa [nativePositionQuadraticMeshRead] using
        (((h00.sub h01).add h10).sub h11).mul_left ((B : ℂ) / (4 * Real.pi))

/-- The normalized engineering mass pays the signed diagonal contact of
one ordinary cut at divisor one. -/
theorem finiteWindowQuadraticContact_enorm_le_engineeringMass {f : ℕ} {d : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 d) (T κ R a : ℝ)
    [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hR1 : R ≤ 1) (hκ : 0 < κ) (ha : 0 < a)
    (β : Fin f → Bool × Bool) (ν : VM f 0)
    (lab : NativePositionLocalLabel 0) (hl : nativePositionLocalWordLabels.degree 0 lab = 2) :
    ‖nativePositionContactAmplitude trim (nativePositionTrimGeometryT T R hR) β 1 ν lab‖ₑ ≤
      (72 * ENNReal.ofReal ((a^2)⁻¹)) * nativeJetMass T κ a R R d ν := by
  have h := nativePositionContactAmplitudeT_enorm_le_engineeringMass_degreeTwo
    trim T κ R a hR hR1 hκ ha β 1 ν lab hl
  let v := (a * Real.sqrt R)^f * R^(ordinaryJetOrder d)
  let V := ∫⁻ x : (Fin f ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ,
    referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂ν.variation
  have hMass : nativeJetMass T κ a R R d ν = ENNReal.ofReal (v / R^2) * V := by
    unfold nativeJetMass
    have hSmul (x : Pos f 0) : (fun i => R • x i) = R • x := by
      funext i
      rfl
    simp only [Nat.add_zero, mul_pow, v, V, hSmul]
    rfl
  have hScale : ((a^2 * R^2)⁻¹) * v = (a^2)⁻¹ * (v / R^2) := by
    rw [mul_inv, div_eq_mul_inv]
    ring
  rw [hMass]
  calc
    _ ≤ 72 * ENNReal.ofReal ((a^2 * R^2)⁻¹) * (ENNReal.ofReal v * V) := by
      simp only [inv_one, enorm_one, one_mul] at h
      exact h
    _ = _ := by
      simp only [← mul_assoc]
      rw [mul_assoc (72 : ℝ≥0∞), ← ENNReal.ofReal_mul (by positivity), hScale,
        ENNReal.ofReal_mul (by positivity), ← mul_assoc]

private theorem quadraticMesh_error_le_of_mass
    (D : AdaptedInfraredCutoffData) {B : ℝ} (hB : 0 < B) (j : ℕ) (κ ρ R : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hR : 0 < R)
    [Fact (0 < (packet7InitialRadius D/2)*B)]
    [Fact (0 < R*((packet7InitialRadius D/2)*B))]
    [Fact (0 < (R/2)*((packet7InitialRadius D/2)*B))]
    (hFine : Real.pi / ((packet7InitialRadius D/2)*B) ≤ R/2/2)
    (hPeriod : Real.pi ≤ B) (ω : ℤˣ) (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) B,
        irEquiv (packet7InitialRadius D) B (⟨n,hn⟩,ω) ∈ lowShellModes (packet7InitialRadius D) B j)
    {f : ℕ} (hf : Even f) (hf₀ : 0 < f) (β : Fin f → Bool × Bool) (d : Fin f → List (Fin 2))
    (trim : NativePositionTrim f 0 d) (ν : VM f 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let T := c/2*B
    let a := ρ * Real.sqrt (1/2)
    let A : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let lab : NativePositionLocalLabel 0 :=
      .inl (nativePositionLocalPairColors (decide (ω = 1)), axis.map fun i => (1,i))
    let J : ℂ := if axis.isSome then (P.sqrtDisc : ℂ) * Complex.I
      else ((((c/2) * P.sqrtDisc) : ℝ) : ℂ)
    let mass := nativeJetMass T κ a R R d ν
    mass < ⊤ →
    ‖nativePositionQuadraticMeshRead c B ω axis (nativeSuccessorPairedJetWord c B T A β d ν) -
      J * nativePositionContactAmplitude trim (nativePositionTrimGeometryT T R hR) β 1 ν lab‖ₑ ≤
      (ENNReal.ofReal (P.sqrtDisc * (2 * Real.pi / (T*(R/2)*ρ^2))) *
        (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ))) * (4 * mass) := by
  intro c P T a A lab J mass hMass
  have ha : 0 < a := mul_pos hρ (Real.sqrt_pos.mpr (by norm_num))
  letI : IsFiniteMeasure ν.variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR hf₀ d ν hMass
  have hPre : ordinaryJetMass T κ ρ (R/2) R d ν ≤ 4 * mass := by
    rw [← nativeJetMass_zeroSources]
    refine (nativeJetMass_pretrim_le_engineering hf d T κ ρ R hρ.le hR ν).trans_eq ?_
    unfold mass nativeJetMass
    simp only [Nat.add_zero, mul_pow]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    rw [← mul_assoc (4 : ℝ≥0∞), ← ENNReal.ofReal_ofNat (n := 4),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 2
    dsimp only [a]
    rw [mul_pow]
    ring
  exact (nativePositionQuadraticContact_meshError_le D hB j κ ρ R hR hκ hρ hFine hPeriod ω axis
    hMode β d trim ν (hPre.trans_lt (ENNReal.mul_lt_top (by norm_num) hMass))).trans
    (mul_le_mul' le_rfl hPre)

private theorem quadraticMesh_tsum_error_le {ι : Type*} (read contact : ι → ℂ)
    (q J : ℂ) (E C : ℝ≥0∞) (mass : ι → ℝ≥0∞)
    (hC : C < ⊤) (hMass : (∑' p, mass p) < ⊤) (hRead : HasSum read q)
    (hContact : ∀ p, ‖contact p‖ₑ ≤ C * mass p)
    (hErr : ∀ p, ‖read p - J * contact p‖ₑ ≤ E * (4 * mass p)) :
    Summable contact ∧ ‖q - J * (∑' p, contact p)‖ₑ ≤ E * (4 * ∑' p, mass p) := by
  have hContactSum : Summable contact := by
    apply (tsum_enorm_ne_top_iff_summable_norm.mp _).of_norm
    have h := ENNReal.tsum_le_tsum hContact
    rw [ENNReal.tsum_mul_left] at h
    exact (h.trans_lt (ENNReal.mul_lt_top hC hMass)).ne
  have hErrSum : (∑' p, ‖read p - J * contact p‖ₑ) ≤ E * (4 * ∑' p, mass p) := by
    simpa only [ENNReal.tsum_mul_left] using ENNReal.tsum_le_tsum hErr
  refine ⟨hContactSum, ?_⟩
  have hDiff : (∑' p, (read p - J * contact p)) = q - J * (∑' p, contact p) := by
    rw [hRead.summable.tsum_sub (hContactSum.mul_left J), tsum_mul_left, hRead.tsum_eq]
  rw [← hDiff]
  exact enorm_tsum_le_tsum_enorm.trans hErrSum

/-- The signed quadratic mesh error of an engineering-mass family is
proportional to the reciprocal scaled period. The measures can already
carry their logarithmic order factors. -/
theorem finiteWindowQuadraticMesh_tsum_error_le_of_engineeringMass
    (D : AdaptedInfraredCutoffData) {B : ℝ} (hB : 0 < B) (j : ℕ)
    (κ ρ R : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hR : 0 < R) (hR1 : R ≤ 1)
    [Fact (0 < (packet7InitialRadius D/2)*B)]
    [Fact (0 < R*((packet7InitialRadius D/2)*B))]
    [Fact (0 < (R/2)*((packet7InitialRadius D/2)*B))]
    (hFine : Real.pi / ((packet7InitialRadius D/2)*B) ≤ R/2/2)
    (hPeriod : Real.pi ≤ B) (ω : ℤˣ) (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) B,
        irEquiv (packet7InitialRadius D) B (⟨n,hn⟩,ω) ∈ lowShellModes (packet7InitialRadius D) B j)
    {ι : Type*} (f : ι → ℕ) (hf : ∀ p, Even (f p)) (hf₀ : ∀ p, 0 < f p)
    (β : ∀ p, Fin (f p) → Bool × Bool) (d : ∀ p, Fin (f p) → List (Fin 2))
    (trim : ∀ p, NativePositionTrim (f p) 0 (d p)) (ν : ∀ p, VM (f p) 0) (q : ℂ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let T := c/2*B
    let a := ρ * Real.sqrt (1/2)
    let A : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let lab : NativePositionLocalLabel 0 :=
      .inl (nativePositionLocalPairColors (decide (ω = 1)), axis.map fun i => (1,i))
    let J : ℂ := if axis.isSome then (P.sqrtDisc : ℂ) * Complex.I
      else ((((c/2) * P.sqrtDisc) : ℝ) : ℂ)
    let contact (p : ι) :=
      nativePositionContactAmplitude (trim p) (nativePositionTrimGeometryT T R hR) (β p) 1 (ν p) lab
    let mass (p : ι) := nativeJetMass T κ a R R (d p) (ν p)
    let read (p : ι) := nativePositionQuadraticMeshRead c B ω axis
      (nativeSuccessorPairedJetWord c B T A (β p) (d p) (ν p))
    let E := ENNReal.ofReal (P.sqrtDisc * (2 * Real.pi / (T*(R/2)*ρ^2))) *
      (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ))
    HasSum read q → (∑' p, mass p) < ⊤ →
    Summable contact ∧ ‖q - J * (∑' p, contact p)‖ₑ ≤ E * (4 * ∑' p, mass p) := by
  intro c P T a A lab J contact mass read E hRead hMass
  have ha : 0 < a := mul_pos hρ (Real.sqrt_pos.mpr (by norm_num))
  let C : ℝ≥0∞ := 72 * ENNReal.ofReal ((a^2)⁻¹)
  have hC : C < ⊤ := ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
  exact quadraticMesh_tsum_error_le read contact q J E C mass hC hMass hRead
    (fun p => finiteWindowQuadraticContact_enorm_le_engineeringMass (trim p) T κ R a
      hR hR1 hκ ha (β p) (ν p) lab rfl)
    (fun p => quadraticMesh_error_le_of_mass D hB j κ ρ R hκ hρ hR hFine hPeriod ω axis
      hMode (hf p) (hf₀ p) (β p) (d p) (trim p) (ν p) ((ENNReal.le_tsum p).trans_lt hMass))

/-- Every shell before the joint stop has all four outgoing mesh corners
at any evaluation period at least as large as the physical period. -/
theorem finiteWindow_quadraticMesh_guards_before_stop
    (w : Window) (j : ℕ) (hj : j < jointStop w) {B : ℝ} (hB : w.L ≤ B) :
    let c := packet7InitialRadius w.D
    let T := c/2*B
    let R := ((2 : ℝ)^j)⁻¹
    Real.pi / T ≤ R/2/2 ∧ Real.pi ≤ B ∧
      ∀ (ω : ℤˣ) n, n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)) →
        ∃ hn : n ∈ irModes c B, irEquiv c B (⟨n,hn⟩,ω) ∈ lowShellModes c B (j+1) := by
  intro c T R
  have hc : 0 < c := packet7InitialRadius_pos w.D
  have hBpos : 0 < B := w.pos.trans_le hB
  have hT : 0 < T := mul_pos (half_pos hc) hBpos
  have hp : 0 < (2 : ℝ)^j := by positivity
  have hR : 0 < R := inv_pos.mpr hp
  have hSide : 16 ≤ R * T :=
    (finiteWindow_preStop_scaledSide_ge w hj).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (half_pos hc).le) hR.le)
  have hFine : Real.pi / T ≤ R/2/2 := by
    apply (div_le_iff₀ hT).mpr
    linarith only [hSide, Real.pi_lt_four]
  have hc1 : c/2 ≤ 1 := by
    let Δ := (packet7C3Parameters w.D).sqrtDisc
    have hΔ : Δ = Real.sqrt (referenceLatticeOrientedMatrix w.D).det := by
      unfold Δ GMT20Parameters.sqrtDisc
      rw [packet7C3_discriminant_eq]
    unfold c packet7InitialRadius
    rw [← hΔ, show 2 * w.D.shell.dStar.val / Δ / 2 = w.D.shell.dStar.val / Δ by ring]
    exact (div_le_one (packet7C3Parameters w.D).sqrtDisc_pos).mpr
      (dStar_le_packet7C3_sqrtDisc w.D)
  have hPeriod : Real.pi ≤ B := calc
    _ ≤ 16 := by linarith only [Real.pi_lt_four]
    _ ≤ R*T := hSide
    _ ≤ 1*T := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) hT.le
    _ ≤ B := by
      rw [one_mul]
      simpa only [T, one_mul] using mul_le_mul_of_nonneg_right hc1 hBpos.le
  have hSize : (2*Real.pi/c) * 2^(j+1) ≤ B := by
    have hDyadic := (le_div_iff₀ hp).mp (show 16 ≤ T / (2 : ℝ)^j by rwa [div_eq_inv_mul])
    rw [div_mul_eq_mul_div, div_le_iff₀ hc, pow_succ]
    have hPi := mul_le_mul_of_nonneg_right (show 2 * Real.pi ≤ 16 by linarith only [Real.pi_lt_four]) hp.le
    dsimp only [T] at hDyadic
    nlinarith only [hDyadic, hPi]
  refine ⟨hFine,hPeriod,fun ω n hn => ?_⟩
  obtain ⟨hm, hLow⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c hc hBpos (j+1) hSize n
    (by simpa only [Finset.insert_comm] using hn)
  exact ⟨hm, hLow ω⟩

/-- A common raw mass price pays the summed reciprocal-period errors on
the stopped prefix, including at evaluation periods above the physical one. -/
theorem finiteWindow_sum_quadraticMeshError_le
    (w : Window) (H : ℕ) (hH : H ≤ jointStop w) {B : ℝ} (hB : w.L ≤ B)
    (E : ℕ → ℝ≥0∞) (K M : ℝ≥0∞) :
    let T := packet7InitialRadius w.D / 2 * B
    (∀ j < H, E j ≤ ENNReal.ofReal ((((2 : ℝ)^j)⁻¹ * T)⁻¹) * (K * M)) →
      (∑ j ∈ Finset.range H, E j) ≤ ENNReal.ofReal (1/8) * (K*M) := by
  intro T hE
  let T₀ := packet7InitialRadius w.D / 2 * w.L
  let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
  have hT₀ : 0 < T₀ := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  have hT : T₀ ≤ T := mul_le_mul_of_nonneg_left hB (packet7InitialRadius_half_pos w.D).le
  have hInv (j : ℕ) : (R j*T)⁻¹ ≤ (R j*T₀)⁻¹ :=
    inv_anti₀ (mul_pos (by dsimp only [R]; positivity) hT₀)
      (mul_le_mul_of_nonneg_left hT (by dsimp only [R]; positivity))
  calc
    _ ≤ ∑ j ∈ Finset.range H, ENNReal.ofReal ((R j*T₀)⁻¹) * (K*M) :=
      Finset.sum_le_sum fun j hj => (hE j (Finset.mem_range.mp hj)).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (hInv j)) le_rfl)
    _ = ENNReal.ofReal (∑ j ∈ Finset.range H, (R j*T₀)⁻¹) * (K*M) := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg]
      intro j _
      dsimp only [R]
      positivity
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (finiteWindow_sum_inv_scaledSide_le w H hH)) le_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

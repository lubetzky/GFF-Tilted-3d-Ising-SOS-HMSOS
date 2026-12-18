-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedAuxiliaryQuadraticLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneContactBudget
public import TiltedIsing.Impl.Reference.SelectedOrdinaryReflection
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import all TiltedIsing.Impl.Reference.SelectedOrdinaryRotation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryMomentumAction
import all TiltedIsing.Impl.Reference.SelectedOrdinaryReflection

/-! # Chiral symmetry of auxiliary quadratic readouts -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- A retained momentum action moves the Fourier field to the transformed
point and chirality, retaining the phase on its original field block. -/
theorem finiteWindow_field_map_of_momentumAction
    (c B : ℝ) (u : Equiv.Perm (ℤ × ℤ))
    (hu : ∀ n, u n ∈ irModes c B ↔ n ∈ irModes c B)
    (χ : Equiv.Perm ℤˣ) (phase : ℤˣ → ℂ)
    (b b' p : Bool) (x y : ℝ × ℝ)
    (hχ : χ (if b then 1 else -1) = if b' then 1 else -1)
    (hDot : ∀ n, dot (adaptedMode B (u n)) y = dot (adaptedMode B n) x) :
    nativeMomentumAction u hu χ phase (field c B (b,p) x) =
      (if !p then phase (if b then 1 else -1) else 1) • field c B (b',p) y := by
  let k : ℂ := if !p then phase (if b then 1 else -1) else 1
  let h (z : ℝ × ℝ) (n : ℤ × ℤ) : ℂ :=
    Complex.exp ((if p then -Complex.I else Complex.I) * (dot (adaptedMode B n) z : ℂ))
  let V (n : ℤ × ℤ) := phiMode c B (!p) n (if b' then 1 else -1)
  change nativeMomentumAction u hu χ phase
    ((B : ℂ)⁻¹ ^ 2 • ∑ n ∈ irModes c B, h x n • phiMode c B (!p) n (if b then 1 else -1)) =
      k • ((B : ℂ)⁻¹ ^ 2 • ∑ n ∈ irModes c B, h y n • V n)
  simp only [map_smul, map_sum, nativeMomentumAction_phiMode, hχ]
  change (B : ℂ)⁻¹ ^ 2 • (∑ n ∈ irModes c B, h x n • k • V (u n)) = _
  rw [← smul_comm ((B : ℂ)⁻¹ ^ 2) k, ← sum_irModes_perm u hu (fun n => h y n • V n)]
  apply congrArg (((B : ℂ)⁻¹ ^ 2) • ·)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [show h y (u n) = h x n by simp only [h, hDot], smul_comm]

private theorem ordinary_momentumAction_eq_of_seed
    (w : Window) (g B : ℝ)
    (u : Equiv.Perm (ℤ × ℤ))
    (hu : ∀ n, u n ∈ irModes (packet7InitialRadius w.D) B ↔
      n ∈ irModes (packet7InitialRadius w.D) B)
    (χ : Equiv.Perm ℤˣ) (phase : ℤˣ → ℂ) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    (∀ n ω, P.dispersion (χ ω) (P.modeMomentum B (u n)) =
      phase ω * P.dispersion ω (P.modeMomentum B n)) →
    (∀ j z a, phase ((irEquiv c B).symm a).2 *
      P.shellCovariance c B j z (nativeMomentumPerm u hu χ a) = P.shellCovariance c B j z a) →
    nativeMomentumAction u hu χ phase (seed w g B) = seed w g B →
    ∀ j, nativeMomentumAction u hu χ phase (ordinary w g j B) = ordinary w g j B := by
  intro c P hDisp hCov hSeed j
  have hAct : phasedModeMap (nativeMomentumPerm u hu χ)
      (fun a => phase ((irEquiv c B).symm a).2) = nativeMomentumAction u hu χ phase := rfl
  induction j with
  | zero => exact hSeed
  | succ j ih =>
    let z := zAt w g j
    let V := ordinary w g j B
    let X := gmt20NativeShellInput P c B z V
    have hX : nativeMomentumAction u hu χ phase X = X := by
      simp only [X, gmt20NativeShellInput, nativeMomentumAction, phasedModeMap_rescaleEven, map_sub]
      rw [hAct, show nativeMomentumAction u hu χ phase V = V from ih,
        nativeMomentumAction_kinetic P u hu χ phase hDisp z]
    change nativeMomentumAction u hu χ phase (logNormalized
      (partialWick (P.shellCovariance c B j z) (expTrunc (substitute X)))) = _
    conv_rhs =>
      change logNormalized (partialWick (P.shellCovariance c B j z) (expTrunc (substitute X)))
    rw [← hAct, phasedModeMap_logNormalized, phasedModeMap_partialWick _ _ _ (hCov j z)]
    have hPhased : phasedModeMap (nativeMomentumPerm u hu χ)
        (fun a => phase ((irEquiv c B).symm a).2) X = X := hX
    simp only [expTrunc, map_sum, map_smul, map_pow, phasedModeMap_substitute]
    apply congrArg logNormalized
    apply Finset.sum_congr rfl
    intro n _
    exact congrArg
      (fun Y : Alg (irDim c B) => ((n.factorial : ℂ)⁻¹) •
        partialWick (P.shellCovariance c B j z) (substitute Y ^ n)) hPhased

/-- If the lifted seed has both chiral symmetries at the evaluation
period, the ordinary successor retains the finite-mesh relations at every
depth with its actual finite-window ratios. -/
theorem finiteWindowOrdinary_finiteGrad_eq_of_auxiliarySeedSymmetry
    (w : Window) (g B : ℝ) (hB : 0 < B) (j : ℕ) (ω : ℤˣ)
    (hQuarter : nativeQuarterTurnAction (packet7InitialRadius_pos w.D) hB (seed w g B) = seed w g B)
    (hReflect : nativeChiralReflectionAction (packet7InitialRadius_pos w.D) hB (seed w g B) = seed w g B) :
    let V := ordinary w g j B
    let c := packet7InitialRadius w.D
    let d := ((finiteLocalValues c B V).grad 1).2
    (finiteLocalValues c B V).grad ω = (-Complex.I * d, ((ω : ℤ) : ℂ) * d) := by
  intro V c d
  have hc : 0 < c := packet7InitialRadius_pos w.D
  let P := packet7C3Parameters w.D
  have hQ := ordinary_momentumAction_eq_of_seed w g B nativeQuarterTurnPerm
    (nativeQuarterTurn_mem_irModes hc hB) (Equiv.refl ℤˣ) (fun ω => Complex.I * ((ω : ℤ) : ℂ))
    (native_dispersion_nativeQuarterTurn P B) (nativeQuarterTurn_covariance P hc hB) hQuarter j
  have hR := ordinary_momentumAction_eq_of_seed w g B nativeChiralReflection
    (nativeChiralReflection_mem_irModes hc hB) nativeChiralitySwap (fun _ => 1)
    (fun n ω => by rw [one_mul, native_dispersion_chiralReflection])
    (fun k z a => by rw [one_mul]; exact nativeShellCovariance_chiralReflection P hc hB k z a)
    hReflect j
  have hFirst (χ : ℤˣ) := nativeFiniteGrad_fst_eq_of_quarterTurn V χ (fun n =>
    twoPointKernel_eq_phase_of_momentumAction nativeQuarterTurnPerm
      (nativeQuarterTurn_mem_irModes hc hB) (Equiv.refl ℤˣ) (fun ω => Complex.I * ((ω : ℤ) : ℂ))
      V hQ n χ)
  have hSecond := nativeFiniteGrad_snd_neg_eq_of_chiralReflection V (fun n => by
    simpa [nativeChiralReflection, nativeChiralitySwap_apply] using
      twoPointKernel_eq_phase_of_momentumAction nativeChiralReflection
        (nativeChiralReflection_mem_irModes hc hB) nativeChiralitySwap (fun _ => 1) V hR n 1)
  rcases Int.units_eq_one_or ω with rfl | rfl
  · apply Prod.ext
    · simpa [d] using hFirst 1
    · simp [d]
  · apply Prod.ext
    · simpa [d, hSecond] using hFirst (-1)
    · simpa [d] using hSecond

/-- The finite-mesh symmetries pass to the signed grouped plane slopes
once the four auxiliary quadratic meshes converge to their cut sums.
The same outgoing divisor converts all four limits to receiving units. -/
theorem finiteWindowAuxiliaryPlaneSlopes_symmetries_of_meshLimits
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (hSeed : ∀ᶠ B : {S : ℝ // 0 < S} in comap Subtype.val atTop,
      nativeQuarterTurnAction (packet7InitialRadius_pos w.D) B.property (seed w g B.val) =
          seed w g B.val ∧
      nativeChiralReflectionAction (packet7InitialRadius_pos w.D) B.property (seed w g B.val) =
          seed w g B.val) :
    let Side := {S : ℝ // 0 < S}
    let l : Filter Side := comap Subtype.val atTop
    let c := packet7InitialRadius w.D
    let J := ((packet7C3Parameters w.D).sqrtDisc : ℂ) * Complex.I
    let ζ := 1 + zAt w g (j+1)
    let ω (χ : Bool) : ℤˣ := if χ then 1 else -1
    let A (χ : Bool) (ax : Fin 2) :=
      ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) 1 j U
        (nativePositionKineticLabel χ ax) p
    let D (χ : Bool) (ax : Fin 2) :=
      ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) ζ j U
        (nativePositionKineticLabel χ ax) p
    (∀ χ ax, Tendsto (fun S : Side => nativePositionQuadraticMeshRead c S.val (ω χ) (some ax)
        (ordinary w g (j+1) S.val)) l (𝓝 (J * A χ ax))) →
    (∀ χ : Bool, D χ 0 = (-Complex.I * (if χ then 1 else -1)) * D χ 1) ∧
      D false 1 = -D true 1 := by
  intro Side l c J ζ ω A D hLimit
  letI : l.NeBot := comap_val_atTop_neBot
  let read (S : Side) (χ : Bool) (ax : Fin 2) :=
    nativePositionQuadraticMeshRead c S.val (ω χ) (some ax) (ordinary w g (j+1) S.val)
  have hRead : ∀ χ ax, Tendsto (fun S => read S χ ax) l (𝓝 (J * A χ ax)) := hLimit
  have hEq : ∀ᶠ S in l, ∀ (χ : Bool), read S χ 0 = -Complex.I * read S true 1 ∧
      read S χ 1 = (if χ then 1 else -1) * read S true 1 := by
    filter_upwards [hSeed] with S hS χ
    have h := finiteWindowOrdinary_finiteGrad_eq_of_auxiliarySeedSymmetry w g S.val S.property
      (j+1) (ω χ) hS.1 hS.2
    constructor
    · simpa [read, ω, nativePositionQuadraticMeshRead_eq_finiteLocalValues] using congrArg Prod.fst h
    · cases χ <;> simpa [read, ω, nativePositionQuadraticMeshRead_eq_finiteLocalValues] using
        congrArg Prod.snd h
  have hJ : J ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (packet7C3Parameters w.D).sqrtDisc_pos.ne') Complex.I_ne_zero
  have hFirst (χ : Bool) : A χ 0 = -Complex.I * A true 1 := by
    apply mul_left_cancel₀ hJ
    have h := ((hRead true 1).const_mul (-Complex.I)).congr'
      (hEq.mono fun S hS => (hS χ).1.symm)
    calc
      _ = -Complex.I * (J * A true 1) := tendsto_nhds_unique (hRead χ 0) h
      _ = _ := by ring
  have hSecond (χ : Bool) : A χ 1 = (if χ then 1 else -1) * A true 1 := by
    apply mul_left_cancel₀ hJ
    have h := ((hRead true 1).const_mul (if χ then 1 else -1)).congr'
      (hEq.mono fun S hS => (hS χ).2.symm)
    calc
      _ = (if χ then 1 else -1) * (J * A true 1) := tendsto_nhds_unique (hRead χ 1) h
      _ = _ := by ring
  have hScale (χ : Bool) (ax : Fin 2) : D χ ax = ζ⁻¹ * A χ ax := by
    dsimp only [D, A, finiteWindowGroupedPlaneOrdinaryContact]
    have hDegree : nativePositionLocalWordLabels.degree 0 (nativePositionKineticLabel χ ax) / 2 = 1 := by
      cases χ <;> fin_cases ax <;> decide
    simp_rw [nativePositionContactAmplitude_eq_rescale _ _ _ ζ, hDegree, pow_one, tsum_mul_left]
  constructor
  · intro χ
    rw [hScale χ 0, hScale χ 1, hFirst χ, hSecond χ]
    cases χ <;> simp <;> ring
  · rw [hScale false 1, hScale true 1, hSecond false]
    simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

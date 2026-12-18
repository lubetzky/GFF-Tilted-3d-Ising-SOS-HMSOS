-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistoryModeBridge
import Mathlib.Tactic

/-! # Finite-window shell readout

The all-mode source in the calibrated ultraviolet weight is the same source used by the finite
 history. The identity is carried through each absorbed shell and the terminal integration
before expanding the mixed derivative into the one-hot mode rows (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

variable (w : Window) (g : ℝ) {m : ℕ}
  (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))

private theorem sum_pilotMode_eq_sum_modes {X : Type*} [AddCommMonoid X]
    (f : ℤ × ℤ → X) :
    (∑ a : PilotMode w, f a.1) =
      ∑ a ∈ packet9Actual21ModeIndices w.L w.M, f a := by
  classical
  dsimp only [PilotMode]
  exact (Finset.sum_subtype (s := packet9Actual21ModeIndices w.L w.M)
    (p := fun a : ℤ × ℤ => a ∈ packet9Actual21ModeIndices w.L w.M)
    (by intro a; rfl) f).symm

private theorem sum_pilotEntry_eq_sum_modes {X : Type*} [AddCommMonoid X]
    (f : (ℤ × ℤ) → (ℤ × ℤ) → ℤˣ → X) :
    (∑ e : PilotEntry w, f e.1 e.2.1 e.2.2) =
      ∑ a ∈ packet9Actual21ModeIndices w.L w.M,
        ∑ d ∈ packet9Actual21ModeIndices w.L w.M, ∑ χ : ℤˣ, f a d χ := by
  classical
  simp only [Fintype.sum_prod_type]
  change (∑ a : PilotMode w, ∑ d : PilotMode w, ∑ χ : ℤˣ, f a.1 d.1 χ) = _
  calc
    _ = ∑ a ∈ packet9Actual21ModeIndices w.L w.M,
        ∑ d : PilotMode w, ∑ χ : ℤˣ, f a d.1 χ :=
        sum_pilotMode_eq_sum_modes w
        (fun a => ∑ d : PilotMode w, ∑ χ : ℤˣ, f a d.1 χ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      exact sum_pilotMode_eq_sum_modes w (fun d => ∑ χ : ℤˣ, f a d χ)

/-- Summing all actual finite density modes with their inverse initial-density factors gives the
calibrated profile insertion of the UV step. The chirality-dependent calibration stays on
the same mode row, and the periodized Fourier coefficient is replaced by its coefficientwise
identity with the bare profile transform. -/
theorem packet9PilotUVModeWeight_allModes_eq_W_zero
    (t : Fin m → ℂ) :
    packet9PilotUVModeWeight w g J (fun e => e) (fun i _ => t i) =
      W w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) 0 t := by
  classical
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let b := gmt20NativeUVRadius w.M
  let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
  have hsource :
      (∑ i : Fin m, ∑ e : PilotEntry w,
        (t i * (packet9InitialDensity w.D g e.2.2)⁻¹) •
          packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2) =
        gmt20SignedUVSourceTerm P packet7C3UVProfile w.L (w.M : ℤ) F t := by
    classical
    unfold gmt20SignedUVSourceTerm gmt20NativeProfileInsertion
    simp only [Finset.smul_sum]
    have hentry (i : Fin m) :
        (∑ e : PilotEntry w,
          (t i * (packet9InitialDensity w.D g e.2.2)⁻¹) •
            packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2) =
        ∑ a ∈ packet9Actual21ModeIndices w.L w.M,
          ∑ d ∈ packet9Actual21ModeIndices w.L w.M,
            ∑ χ : ℤˣ,
              (t i * (packet9InitialDensity w.D g χ)⁻¹) •
                packet9Actual21ModeTerm w.D w.L w.M J i a d χ := by
      exact sum_pilotEntry_eq_sum_modes (w := w) (fun a d χ =>
        (t i * (packet9InitialDensity w.D g χ)⁻¹) •
          packet9Actual21ModeTerm w.D w.L w.M J i a d χ)
    simp_rw [hentry]
    simp only [packet9Actual21ModeTerm, packet9Actual21ModeCoefficient,
      packet9AdaptedSpatialFourierAt_eq_bare w.D w.pos J]
    simp only [F, packet9BareProfileFourier]
    dsimp only [packet9Actual21ModeIndices]
    simp only [P]
    simp only [smul_smul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro d hd
    apply Fintype.sum_congr
    intro χ
    congr 1
    ring
  unfold packet9PilotUVModeWeight W gmt20SignedUVWeight
  rw [show (∑ i : Fin m, ∑ e : PilotEntry w,
      (t i * (packet9InitialDensity w.D g e.2.2)⁻¹) •
        packet9Actual21ModeTerm w.D w.L w.M J i e.1 e.2.1 e.2.2) =
      gmt20SignedUVSourceTerm P packet7C3UVProfile w.L (w.M : ℤ)
        (packet9BareProfileFourier J (packet9InitialDensity w.D g)) t by
        simpa [P, F] using hsource]

/-- The all-mode amplitude history is the same history at every scale. The UV equality is
proved coefficientwise above; each later step is the identical absorbed-shell recursion. -/
theorem packet9PilotAmplitudeHistory_allModes_eq_W (j : ℕ) (t : Fin m → ℂ) :
    packet9PilotAmplitudeHistory w g J (fun i _ => t i) j =
      W w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j t := by
  induction j with
  | zero =>
      exact packet9PilotUVModeWeight_allModes_eq_W_zero w g J t
  | succ j ih =>
      simp [packet9PilotAmplitudeHistory, W, ih]

/-- Before the joint stop, the all-mode shell equals the scalar-subtracted shell; at the
joint stop it equals the terminal integration; after the stop both histories vanish. -/
theorem packet9PilotAmplitudeShell_allModes_eq_piecewise (j : ℕ) (t : Fin m → ℂ) :
    packet9PilotAmplitudeShell w g J j (fun i _ => t i) =
      if j < jointStop w then
        shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j t
      else if j = jointStop w then
        terminal w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
          (jointStop w) t
      else 0 := by
  classical
  let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
  have hall (k : ℕ) (u : Fin m → ℂ) :
      packet9PilotAmplitudeHistory w g J (fun i _ => u i) k = W w g F k u := by
    simpa [F] using packet9PilotAmplitudeHistory_allModes_eq_W w g J k u
  have hvac (k : ℕ) :
      packet9PilotAmplitudeHistory w g J (0 : Fin m → PilotEntry w → ℂ) k =
        W w g F k 0 := by
    have hz : (fun i : Fin m => fun _ : PilotEntry w => (0 : ℂ)) =
        (0 : Fin m → PilotEntry w → ℂ) := by
      ext i e
      simp
    rw [← hz]
    exact hall k (fun _ => 0)
  by_cases hj : j < jointStop w
  · simp [packet9PilotAmplitudeShell, shell, logRatio, F, hj, hall, hvac]
  · by_cases hje : j = jointStop w
    · subst j
      simp [packet9PilotAmplitudeShell, terminal, logRatio, F, hall, hvac]
    · simp [packet9PilotAmplitudeShell, hj, hje]

private theorem packet9PilotCoordsLinearApply {m n : ℕ} (L : Alg m →ₗ[ℂ] Alg n)
    (U : Finset (Fin (4 * n))) (x : Alg m) :
    (basis n).coord U (L x) =
      ∑ S : Finset (Fin (4 * m)),
        (basis m).coord S x * (basis n).coord U (L (basis m S)) := by
  classical
  conv_lhs => rw [← (basis m).sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [← Module.Basis.coord_apply]

private theorem packet9PilotCoordsMulApply {m : ℕ} (U : Finset (Fin (4 * m)))
    (x y : Alg m) :
    (basis m).coord U (x * y) =
      ∑ S : Finset (Fin (4 * m)), ∑ T : Finset (Fin (4 * m)),
        (basis m).coord S x * (basis m).coord T y *
          (basis m).coord U (basis m S * basis m T) := by
  classical
  conv_lhs => rw [← (basis m).sum_repr x, ← (basis m).sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  simp_rw [← Module.Basis.coord_apply]
  rw [Finset.sum_comm]

private theorem packet9PilotCoordsConst {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} (a : Alg n) (z : X) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun _ : X => a) z := by
  intro S
  exact analyticAt_const

private theorem packet9PilotCoordsLinearMap {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {m n : ℕ} (L : Alg m →ₗ[ℂ] Alg n) {f : X → Alg m} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => L (f x)) z := by
  intro U
  have heq : (fun x => (basis n).coord U (L (f x))) =
      ∑ S : Finset (Fin (4 * m)),
        fun x => (basis m).coord S (f x) * (basis n).coord U (L (basis m S)) := by
    funext x
    simpa only [Finset.sum_apply] using packet9PilotCoordsLinearApply L U (f x)
  rw [heq]
  apply Finset.univ.analyticAt_sum
  intro S hS
  exact (hf S).mul analyticAt_const

private theorem packet9PilotCoordsAdd {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} {f h : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (hh : Packet9FiniteWindowAlgCoordsAnalytic h z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x + h x) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S (f x + h x)) z
  simp only [map_add]
  exact (hf S).add (hh S)

private theorem packet9PilotCoordsSmul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} {a : X → ℂ} {f : X → Alg n} {z : X}
    (ha : AnalyticAt ℂ a z) (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => a x • f x) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S (a x • f x)) z
  simp only [map_smul, smul_eq_mul]
  exact ha.mul (hf S)

private theorem packet9PilotCoordsMul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} {f h : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (hh : Packet9FiniteWindowAlgCoordsAnalytic h z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x * h x) z := by
  intro U
  have heq : (fun x => (basis n).coord U (f x * h x)) =
      ∑ S : Finset (Fin (4 * n)), ∑ T : Finset (Fin (4 * n)),
        fun x => (basis n).coord S (f x) * (basis n).coord T (h x) *
          (basis n).coord U (basis n S * basis n T) := by
    funext x
    simpa only [Finset.sum_apply] using packet9PilotCoordsMulApply U (f x) (h x)
  rw [heq]
  apply Finset.univ.analyticAt_sum
  intro S hS
  apply Finset.univ.analyticAt_sum
  intro T hT
  exact ((hf S).mul (hh T)).mul analyticAt_const

private theorem packet9PilotCoordsPow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) (k : ℕ) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x ^ k) z := by
  induction k with
  | zero =>
      simpa only [pow_zero] using packet9PilotCoordsConst (1 : Alg n) z
  | succ k ih =>
      simpa only [pow_succ] using packet9PilotCoordsMul ih hf

private theorem packet9PilotCoordsExpTrunc {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => expTrunc (f x)) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S (expTrunc (f x))) z
  simp only [expTrunc, map_sum, map_smul, smul_eq_mul]
  have hsum : AnalyticAt ℂ
      (∑ k ∈ Finset.range (4 * n + 2),
        fun x => ((k.factorial : ℂ)⁻¹) * (basis n).coord S (f x ^ k)) z := by
    apply (Finset.range (4 * n + 2)).analyticAt_sum
    intro k hk
    exact analyticAt_const.mul (packet9PilotCoordsPow hf k S)
  convert hsum using 1
  ext x
  simp

private theorem packet9PilotCoordsLogNormalized {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (h0 : scalarPart (f z) ≠ 0) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => logNormalized (f x)) z := by
  have hscalar : AnalyticAt ℂ (fun x => scalarPart (f x)) z := by
    change AnalyticAt ℂ (fun x => (basis n).coord ∅ (f x)) z
    exact hf ∅
  have hinv : AnalyticAt ℂ (fun x => (scalarPart (f x))⁻¹) z := hscalar.inv h0
  have hscaled := packet9PilotCoordsSmul hinv hf
  have hbase := packet9PilotCoordsAdd hscaled (packet9PilotCoordsConst (-1) z)
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S
    (∑ k ∈ Finset.range (4 * n + 2),
      ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) •
        (((scalarPart (f x))⁻¹ • f x - 1) ^ (k + 1)))) z
  simp only [map_sum, map_smul, smul_eq_mul]
  have hsum : AnalyticAt ℂ
      (∑ k ∈ Finset.range (4 * n + 2),
        fun x => ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
          (basis n).coord S (((scalarPart (f x))⁻¹ • f x - 1) ^ (k + 1))) z := by
    apply (Finset.range (4 * n + 2)).analyticAt_sum
    intro k hk
    exact analyticAt_const.mul (packet9PilotCoordsPow hbase (k + 1) S)
  convert hsum using 1
  ext x
  simp

private theorem packet9PilotAmplitudeVacuum_eq_W
    (j : ℕ) :
    packet9PilotAmplitudeHistory w g J (0 : Fin m → PilotEntry w → ℂ) j =
      W w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j 0 := by
  have hz : (fun i : Fin m => fun _ : PilotEntry w => (0 : ℂ)) =
      (0 : Fin m → PilotEntry w → ℂ) := by
    ext i e
    simp
  rw [← hz]
  exact packet9PilotAmplitudeHistory_allModes_eq_W w g J j (fun _ => 0)

private theorem packet9PilotAmplitudeVacuum_ne_zero
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (j : ℕ) (hj : j ≤ jointStop w) :
    scalarPart (packet9PilotAmplitudeHistory w g J
      (0 : Fin m → PilotEntry w → ℂ) j) ≠ 0 := by
  rw [packet9PilotAmplitudeVacuum_eq_W w g J j]
  exact hreg.2.2.2.2.1 j hj

private theorem packet9PilotAmplitudeHistory_algCoordsAnalytic
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (j : ℕ) (hj : j ≤ jointStop w) :
    Packet9FiniteWindowAlgCoordsAnalytic
      (fun A : Fin m → PilotEntry w → ℂ => packet9PilotAmplitudeHistory w g J A j) 0 := by
  induction j with
  | zero =>
      exact packet9PilotUVModeWeight_algCoordsAnalytic w g J (fun e => e)
  | succ j ih =>
      have hcoords := ih (by omega)
      have hvac := packet9PilotAmplitudeVacuum_ne_zero w g J hreg j (by omega)
      have hlog := packet9PilotCoordsLogNormalized hcoords hvac
      let P := packet7C3Parameters w.D
      let c := packet7InitialRadius w.D
      let K := localQuadratic c w.L (fun _ => 0) (fun χ =>
        (zAt w g j * Complex.I * P.sqrtDisc,
          -zAt w g j * ((χ : ℤ) : ℂ) * P.sqrtDisc))
      have hsub := packet9PilotCoordsAdd hlog
        (packet9PilotCoordsConst (-K) (0 : Fin m → PilotEntry w → ℂ))
      have hinput := packet9PilotCoordsLinearMap
        (rescaleEven (1 + zAt w g j)⁻¹) hsub
      have hshellInput : Packet9FiniteWindowAlgCoordsAnalytic
          (fun A : Fin m → PilotEntry w → ℂ =>
            gmt20NativeShellInput P c w.L (zAt w g j)
              (logNormalized (packet9PilotAmplitudeHistory w g J A j))) 0 := by
        simpa [gmt20NativeShellInput, K, P, c, map_sub, sub_eq_add_neg] using hinput
      have hsubstitute := packet9PilotCoordsLinearMap
        (substitute.toLinearMap) hshellInput
      have hexp := packet9PilotCoordsExpTrunc hsubstitute
      have hwick := packet9PilotCoordsLinearMap
        (partialWick (P.shellCovariance c w.L j (zAt w g j))) hexp
      simpa [packet9PilotAmplitudeHistory, step, integrate, P, c] using hwick

private theorem packet9PilotAmplitudeTerminal_algCoordsAnalytic
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    Packet9FiniteWindowAlgCoordsAnalytic
      (fun A : Fin m → PilotEntry w → ℂ =>
        integrate (low w (jointStop w))
          (logNormalized (packet9PilotAmplitudeHistory w g J A (jointStop w)))) 0 := by
  have hcoords := packet9PilotAmplitudeHistory_algCoordsAnalytic w g J hreg (jointStop w)
    (Nat.le_refl (jointStop w))
  have hvac := packet9PilotAmplitudeVacuum_ne_zero w g J hreg (jointStop w)
    (Nat.le_refl (jointStop w))
  have hlog := packet9PilotCoordsLogNormalized hcoords hvac
  have hsub := packet9PilotCoordsLinearMap (substitute.toLinearMap) hlog
  have hexp := packet9PilotCoordsExpTrunc hsub
  exact packet9PilotCoordsLinearMap (partialWick (low w (jointStop w))) hexp

private theorem packet9PilotAmplitudeShellInput_algCoordsAnalytic
    (j : ℕ)
    (hcoords : Packet9FiniteWindowAlgCoordsAnalytic
      (fun A : Fin m → PilotEntry w → ℂ => packet9PilotAmplitudeHistory w g J A j) 0)
    (hvac : scalarPart (packet9PilotAmplitudeHistory w g J
      (0 : Fin m → PilotEntry w → ℂ) j) ≠ 0) :
    Packet9FiniteWindowAlgCoordsAnalytic
      (fun A : Fin m → PilotEntry w → ℂ =>
        gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L
          (zAt w g j) (logNormalized (packet9PilotAmplitudeHistory w g J A j))) 0 := by
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let K := localQuadratic c w.L (fun _ => 0) (fun χ =>
    (zAt w g j * Complex.I * P.sqrtDisc,
      -zAt w g j * ((χ : ℤ) : ℂ) * P.sqrtDisc))
  have hlog := packet9PilotCoordsLogNormalized hcoords hvac
  have hsub := packet9PilotCoordsAdd hlog
    (packet9PilotCoordsConst (-K) (0 : Fin m → PilotEntry w → ℂ))
  have hinput := packet9PilotCoordsLinearMap (rescaleEven (1 + zAt w g j)⁻¹) hsub
  simpa [gmt20NativeShellInput, K, P, c, map_sub, sub_eq_add_neg] using hinput

/-- Every labelled-mode shell has a joint analytic germ on the same vacuum domain as the 
history. The proof carries coordinate analyticity through the absorbed step and the terminal
integration, using the scalar vacuum guards from `ScalarHistoryRegularity`. -/
theorem packet9PilotAmplitudeShell_analyticAt_of_regular
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (j : ℕ) : AnalyticAt ℂ (packet9PilotAmplitudeShell w g J j) 0 := by
  classical
  by_cases hj : j < jointStop w
  · have hcoordsNext := packet9PilotAmplitudeHistory_algCoordsAnalytic
      w g J hreg (j + 1) (by omega)
    have hvacNext := packet9PilotAmplitudeVacuum_ne_zero w g J hreg (j + 1) (by omega)
    have hratio := packet9FiniteWindowLogRatio_analyticAt_of_coords
      (fun A : Fin m → PilotEntry w → ℂ => packet9PilotAmplitudeHistory w g J A (j + 1))
      (0 : Fin m → PilotEntry w → ℂ) hcoordsNext hvacNext
    have hcoordsPrev := packet9PilotAmplitudeHistory_algCoordsAnalytic
      w g J hreg j (by omega)
    have hvacPrev := packet9PilotAmplitudeVacuum_ne_zero w g J hreg j (by omega)
    have hinput := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J j
      hcoordsPrev hvacPrev
    have hscalar : AnalyticAt ℂ (fun A : Fin m → PilotEntry w → ℂ =>
        scalarPart (gmt20NativeShellInput (packet7C3Parameters w.D)
          (packet7InitialRadius w.D) w.L (zAt w g j)
          (logNormalized (packet9PilotAmplitudeHistory w g J A j)))) 0 := by
      change AnalyticAt ℂ (fun A => (basis (irDim (packet7InitialRadius w.D) w.L)).coord ∅
        (gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L
          (zAt w g j) (logNormalized (packet9PilotAmplitudeHistory w g J A j)))) 0
      exact hinput ∅
    unfold packet9PilotAmplitudeShell
    simp only [if_pos hj]
    exact hratio.sub hscalar
  · by_cases hje : j = jointStop w
    ·
      have hcoords := packet9PilotAmplitudeTerminal_algCoordsAnalytic w g J hreg
      have hterminalVac : scalarPart
          (integrate (low w (jointStop w))
            (logNormalized (packet9PilotAmplitudeHistory w g J
              (0 : Fin m → PilotEntry w → ℂ) (jointStop w)))) ≠ 0 := by
        rw [packet9PilotAmplitudeVacuum_eq_W w g J (jointStop w)]
        rcases hreg with ⟨_, _, _, _, _, _, _, _, _, hterminal, _, _, _, _⟩
        exact hterminal
      have hratio := packet9FiniteWindowLogRatio_analyticAt_of_coords
        (fun A : Fin m → PilotEntry w → ℂ =>
          integrate (low w (jointStop w))
            (logNormalized (packet9PilotAmplitudeHistory w g J A (jointStop w))))
        (0 : Fin m → PilotEntry w → ℂ) hcoords hterminalVac
      unfold packet9PilotAmplitudeShell
      simp only [if_neg hj, if_pos hje]
      simpa only [hje] using hratio
    · unfold packet9PilotAmplitudeShell
      simp only [if_neg hj, if_neg hje]
      exact (analyticAt_const : AnalyticAt ℂ (fun _ : Fin m → PilotEntry w → ℂ => (0 : ℂ)) 0)

private noncomputable def packet9PilotOnehotAmplitudeMap
    (r : Fin m → PilotEntry w) :
    (Fin m → ℂ) →L[ℂ] (Fin m → PilotEntry w → ℂ) :=
  { toLinearMap :=
      { toFun := fun t i e => if e = r i then t i else 0
        map_add' := by
          intro x y
          ext i e
          by_cases h : e = r i <;> simp [h, add_mul]
        map_smul' := by
          intro c t
          ext i e
          by_cases h : e = r i <;> simp [h, smul_eq_mul, mul_assoc] }
    cont := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro e
      by_cases h : e = r i
      · have hc : Continuous (fun t : Fin m → ℂ => t i) :=
          (continuous_apply i)
        simpa only [if_pos h] using hc
      · have hc : Continuous (fun _ : Fin m → ℂ => (0 : ℂ)) := continuous_const
        simpa only [if_neg h] using hc }

private theorem packet9PilotEntryShell_analyticAt_of_regular
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (r : Fin m → PilotEntry w) (j : ℕ) :
    AnalyticAt ℂ (entryShell w g J r j) 0 := by
  let L := packet9PilotOnehotAmplitudeMap w r
  have hzero : L 0 = 0 := by
    ext i e
    by_cases h : e = r i <;> simp [L, packet9PilotOnehotAmplitudeMap, h]
  have hcomp : AnalyticAt ℂ
      (fun t : Fin m → ℂ => packet9PilotAmplitudeShell w g J j (L t)) 0 := by
    exact (packet9PilotAmplitudeShell_analyticAt_of_regular w g J hreg j).comp_of_eq
      (L.analyticAt 0) (by simpa [hzero])
  have heq : (fun t : Fin m → ℂ =>
      packet9PilotAmplitudeShell w g J j
        (fun i e => if e = r i then t i else 0)) = entryShell w g J r j := by
    funext t
    exact packet9PilotAmplitudeShell_onehot_eq_entryShell w g J r t j
  rw [← heq]
  exact hcomp

/-- The exact shell equality at the rowwise readout boundary. The all-mode sum agrees with the
calibrated shell through every absorbed step and the terminal integration; joint analyticity
then licenses the finite multilinear decomposition into one-hot rows. -/
theorem packet9EntryShellReadout_of_scalarRegularity (j : ℕ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    EntryShellReadout w g J j := by
  classical
  refine ⟨hreg, ?_, ?_⟩
  · intro r
    exact packet9PilotEntryShell_analyticAt_of_regular w g J hreg r j
  · have hAmp := packet9PilotAmplitudeShell_analyticAt_of_regular w g J hreg j
    have hsum := packet9PilotAmplitudeShell_mixedDerivative_eq_entryShell_sum
      w g J j hAmp
    by_cases hj : j < jointStop w
    · have hfun : (fun t : Fin m → ℂ =>
          packet9PilotAmplitudeShell w g J j (fun i _ => t i)) =
        shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j := by
        funext t
        simpa [hj] using packet9PilotAmplitudeShell_allModes_eq_piecewise w g J j t
      have hderiv := congrArg gmt20MixedDerivative hfun
      calc
        comparisonShell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
            (jointStop w) j =
          gmt20MixedDerivative
            (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) := by
              simp [comparisonShell, hj]
        _ = ∑ r : Fin m → PilotEntry w,
            gmt20MixedDerivative (entryShell w g J r j) := by
              rw [← hderiv]
              exact hsum
    · by_cases hje : j = jointStop w
      · have hfun : (fun t : Fin m → ℂ =>
            packet9PilotAmplitudeShell w g J j (fun i _ => t i)) =
          terminal w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
            (jointStop w) := by
          funext t
          simpa [hj, hje] using packet9PilotAmplitudeShell_allModes_eq_piecewise w g J j t
        have hderiv := congrArg gmt20MixedDerivative hfun
        calc
          comparisonShell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
              (jointStop w) j =
            gmt20MixedDerivative
              (terminal w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
                (jointStop w)) := by
                  simp [comparisonShell, hj, hje]
          _ = ∑ r : Fin m → PilotEntry w,
              gmt20MixedDerivative (entryShell w g J r j) := by
                rw [← hderiv]
                exact hsum
      · have hfun : (fun t : Fin m → ℂ =>
            packet9PilotAmplitudeShell w g J j (fun i _ => t i)) =
          (fun _ : Fin m → ℂ => (0 : ℂ)) := by
          funext t
          simpa [hj, hje] using packet9PilotAmplitudeShell_allModes_eq_piecewise w g J j t
        have hderiv := congrArg gmt20MixedDerivative hfun
        have hzero : ∑ r : Fin m → PilotEntry w,
            gmt20MixedDerivative (entryShell w g J r j) = 0 := by
          rw [← hsum, hderiv]
          simp [gmt20MixedDerivative]
        simp [comparisonShell, hj, hje, hzero]

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow

end

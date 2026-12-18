-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.LatticeTelescope
public import TiltedIsing.Impl.RG.NativeSourceShellRadiusByEdgeSet
public import TiltedIsing.Impl.RG.SelectedNativeResponseTie
import Mathlib.Tactic

/-! # Native lattice telescope with support-indexed source radii

This sibling of `LatticeTelescope` uses the native Taylor data
whose radius is chosen separately for each finite edge support. The coefficient
symmetry calculation is stated at arbitrary order; the shell and tuple exchange
is the same absolute-summability argument as in the physical telescope
(the proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]).
-/

@[expose] public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.RG TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

private theorem packet9_native_tuple_product_summable {ι : Type*} {m : ℕ}
    (f : Fin m → ι → ℝ) (hf₀ : ∀ i x, 0 ≤ f i x)
    (hf : ∀ i, Summable (f i)) :
    Summable (fun e : Fin m → ι => ∏ i, f i (e i)) := by
  induction m with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
      have hTail := ih (fun i => f i.succ) (fun i => hf₀ i.succ) (fun i => hf i.succ)
      have hProd := (hf 0).mul_of_nonneg hTail (hf₀ 0)
        (fun x => Finset.prod_nonneg fun i _ => hf₀ i.succ (x i))
      let e : (Fin (m + 1) → ι) ≃ ι × (Fin m → ι) :=
        (Fin.insertNthEquiv (fun _ : Fin (m + 1) => ι) 0).symm
      refine (e.summable_iff.mpr hProd).congr fun x => ?_
      change f 0 (x 0) * (∏ i : Fin m, f i.succ (x i.succ)) = _
      rw [Fin.prod_univ_succ]

private theorem packet9_native_joint_shell_exchange {ι : Type*} {f : ℕ → ι → ℂ}
    {g u : ι → ℂ} (hJoint : Summable (fun p : ℕ × ι => f p.1 p.2))
    (hPoint : ∀ i, HasSum (fun j => f j i) (g i - u i))
    (hg : Summable g) (hu : Summable u) :
    HasSum (fun j => ∑' i, f j i) (∑' i, g i - ∑' i, u i) := by
  have hOuter := hJoint.hasSum.prod_fiberwise fun j => (hJoint.prod_factor j).hasSum
  have hSwap : Summable (fun p : ι × ℕ => f p.2 p.1) := hJoint.prod_symm
  have hInner := hSwap.hasSum.prod_fiberwise hPoint
  have hInner' : HasSum (fun i : ι => g i - u i) (∑' p : ι × ℕ, f p.2 p.1) := hInner
  have hDifference := hg.hasSum.sub hu.hasSum
  have hValue := hInner'.unique hDifference
  have hProductSum : ∑' p : ℕ × ι, f p.1 p.2 = ∑' i, g i - ∑' i, u i := by
    calc
      ∑' p : ℕ × ι, f p.1 p.2 = ∑' p : ι × ℕ, f p.2 p.1 :=
        (Equiv.prodComm ℕ ι).tsum_eq (fun p : ι × ℕ => f p.2 p.1)
      _ = ∑' i, g i - ∑' i, u i := hValue
  exact hProductSum ▸ hOuter

private theorem packet9_native_two_rpow_le_one (j : ℕ) :
    (2 : ℝ) ^ (-(3 : ℝ) * j / 4) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith)

private theorem packet9_native_kernel_bound_of_decay {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c) {m j : ℕ} {S : ℝ} {z : ℂ}
    (h : ‖z‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
      Real.exp (-c * Real.sqrt S)) : ‖z‖ ≤ C ^ m := by
  exact h.trans ((mul_exp_neg_sqrt_le (by positivity) hc.le).trans
    (mul_le_of_le_one_right (by positivity) (packet9_native_two_rpow_le_one j)))

private theorem packet9_native_tupleReadout_eq_of_symmetric_expansion
    (G : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → ℂ)
    (W : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ)
    {C : ℝ} (hC : 0 < C) (hW : ∀ m e, ‖W m e‖ ≤ C ^ m)
    (hW0 : ∀ e, W 0 e = 0)
    (hsym : ∀ m (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)),
      W m (e ∘ σ) = W m e)
    (hexp : ∀ E, ∃ r : ℝ, 0 < r ∧
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ < r →
        HasSum (fun m => coefficientRgSourceTaylorSum m
          (fun e => W m (fun i => (e i).1)) A) (G E A))
    {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    coefficientRgSourceTupleReadout G e = W m e := by
  let F := coefficientRgSourceTupleSupport e
  obtain ⟨r, hr, hExp⟩ := hexp F
  let u (i : Fin m) : F :=
    ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ i)⟩
  let T : CoefficientRgSourceTaylorControl F (G F) (fun _ _ => 0) :=
    { kernel := fun _ _ _ => 0
      uvKernel := fun k v => W k (fun i => (v i).1)
      C := C
      C_pos := hC
      r₀ := r
      r₀_pos := hr
      kernel_bound := fun _ k _ => by
        rw [norm_zero]
        exact mul_nonneg (pow_nonneg hC.le k) (Real.rpow_nonneg two_pos.le _)
      uvKernel_bound := fun k e => hW k (fun i => (e i).1)
      kernel_zero := fun _ _ => rfl
      uvKernel_zero := fun v => hW0 (fun i => (v i).1)
      expansion := by simp [coefficientRgSourceTaylorSum]
      uvExpansion := hExp }
  have h := T.iteratedFDeriv_limit_single m u
  have hsum (σ : Equiv.Perm (Fin m)) :
      T.coefficient m (fun i => u (σ i)) = W m e := by
    change W m (e ∘ σ) + ∑' _ : ℕ, (0 : ℂ) = W m e
    simp [hsym]
  have hlimit : coefficientRgSourceSeriesLimit (G F) (fun _ _ => 0) = G F := by
    funext A
    simp [coefficientRgSourceSeriesLimit]
  rw [hlimit] at h
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at h
  change coefficientRgSourceTaylorReadout (G F) u = _
  have hf : (Nat.factorial m : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [coefficientRgSourceTaylorReadout, h, ← mul_assoc, inv_mul_cancel₀ hf, one_mul]

private theorem packet9_native_analyticAt_of_symmetric_expansion
    (G : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → ℂ)
    (W : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ)
    {C : ℝ} (hC : 0 < C) (hW : ∀ m e, ‖W m e‖ ≤ C ^ m)
    (hW0 : ∀ e, W 0 e = 0)
    (hSym : ∀ m (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)),
      W m (e ∘ σ) = W m e)
    (hExp : ∀ E, ∃ r : ℝ, 0 < r ∧
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ < r →
        HasSum (fun m => coefficientRgSourceTaylorSum m
          (fun e => W m (fun i => (e i).1)) A) (G E A))
    (E : Finset CoefficientRgEdge) : AnalyticAt ℂ (G E) 0 := by
  obtain ⟨r, hr, hSeries⟩ := hExp E
  let control : CoefficientRgSourceTaylorControl E (G E) (fun _ _ => 0) :=
    { kernel := fun _ _ _ => 0
      uvKernel := fun m e => W m (fun i => (e i).1)
      C := C
      C_pos := hC
      r₀ := r
      r₀_pos := hr
      kernel_bound := fun _ m _ => by
        rw [norm_zero]
        exact mul_nonneg (pow_nonneg hC.le m) (Real.rpow_nonneg two_pos.le _)
      uvKernel_bound := fun m e => hW m (fun i => (e i).1)
      kernel_zero := fun _ _ => rfl
      uvKernel_zero := fun e => hW0 (fun i => (e i).1)
      expansion := by simp [coefficientRgSourceTaylorSum]
      uvExpansion := hSeries }
  have hp : HasFPowerSeriesOnBall (G E) control.series 0
      (ENNReal.ofReal control.radius) := by
    have hlim : coefficientRgSourceSeriesLimit (G E) (fun _ _ => 0) = G E := by
      funext A
      simp [coefficientRgSourceSeriesLimit]
    have hControl := control.hasFPowerSeriesOnBall
    rw [hlim] at hControl
    exact hControl
  exact hp.analyticOnNhd 0 (Metric.mem_eball_self hp.r_pos)

private theorem packet9_native_readout_telescope
    [LinearOrder FieldOccurrence] {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν)
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (hNative : T.SourceShellSummabilityByEdgeSet)
    (hProducer : Packet9ResponseIsProducer B
      (fun E => T.uvSource (E := E)) (fun E j => T.shellSource (E := E) j))
    {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    coefficientRgSourceTupleReadout (fun E => (B.sourceFunctional E).limit) e =
      coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) e +
        ∑' j, coefficientRgSourceTupleReadout
          (fun E => T.shellSource (E := E) j) e := by
  classical
  obtain ⟨C, c, hC, hc, W, Wuv, hWsym, hUsym, hW0, hU0,
    hWb, _, hUb, _, hexp⟩ := hNative
  have hWbound (j m : ℕ) (e : Fin m → CoefficientRgEdge) :
      ‖W j m e‖ ≤ C ^ m :=
    packet9_native_kernel_bound_of_decay hC hc (hWb j m e)
  have hUVbound (m : ℕ) (e : Fin m → CoefficientRgEdge) :
      ‖Wuv m e‖ ≤ C ^ m := by
    have h := hUb m e
    exact h.trans (mul_exp_neg_sqrt_le (by positivity) hc.le)
  have hUVexp : ∀ E, ∃ r : ℝ, 0 < r ∧
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ < r →
        HasSum (fun m => coefficientRgSourceTaylorSum m
          (fun e => Wuv m (fun i => (e i).1)) A) (T.uvSource (E := E) A) := by
    intro E
    obtain ⟨r, hr, hA⟩ := hexp E
    exact ⟨r, hr, fun A hAr => (hA A hAr).2⟩
  have hShellExp (j : ℕ) : ∀ E, ∃ r : ℝ, 0 < r ∧
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ < r →
        HasSum (fun m => coefficientRgSourceTaylorSum m
          (fun e => W j m (fun i => (e i).1)) A) (T.shellSource (E := E) j A) := by
    intro E
    obtain ⟨r, hr, hA⟩ := hexp E
    exact ⟨r, hr, fun A hAr => (hA A hAr).1 j⟩
  let E := coefficientRgEdgeTupleSupport e
  let eE (i : Fin m) : E := ⟨e i, mem_coefficientRgEdgeTupleSupport e i⟩
  have hUread : coefficientRgSourceTupleReadout
      (fun F => T.uvSource (E := F)) e = Wuv m e :=
    packet9_native_tupleReadout_eq_of_symmetric_expansion
      (fun F => T.uvSource (E := F)) Wuv hC hUVbound hU0 hUsym hUVexp e
  have hLread (j : ℕ) : coefficientRgSourceTupleReadout
      (fun F => T.shellSource (E := F) j) e = W j m e :=
    packet9_native_tupleReadout_eq_of_symmetric_expansion
      (fun F => T.shellSource (E := F) j) (W j) hC (hWbound j) (hW0 j)
      (hWsym j) (hShellExp j) e
  obtain ⟨rE, hrE, hExp⟩ := hexp E
  have hWControl (j m : ℕ) (v : Fin m → E) :
      ‖W j m (fun i => (v i).1)‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) := by
    have h := hWb j m (fun i => (v i).1)
    exact h.trans (mul_exp_neg_sqrt_le (by positivity) hc.le)
  have hWGlobal (j m : ℕ) (v : Fin m → CoefficientRgEdge) :
      ‖W j m v‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) := by
    exact (hWb j m v).trans (mul_exp_neg_sqrt_le (by positivity) hc.le)
  have hUVControl (m : ℕ) (v : Fin m → E) :
      ‖Wuv m (fun i => (v i).1)‖ ≤ C ^ m := hUVbound m (fun i => (v i).1)
  have hUVGlobal (m : ℕ) (v : Fin m → CoefficientRgEdge) :
      ‖Wuv m v‖ ≤ C ^ m := hUVbound m v
  let control : CoefficientRgSourceTaylorControl E
      (T.uvSource (E := E)) (fun j => T.shellSource (E := E) j) :=
    coefficientRgSourceTaylorControlOfKernels W Wuv C rE hC hrE
      hWGlobal hUVGlobal hW0 hU0 hExp
  have hUsymm (σ : Equiv.Perm (Fin m)) :
      Wuv m (e ∘ σ) = Wuv m e := hUsym m e σ
  have hWsymm (j : ℕ) (σ : Equiv.Perm (Fin m)) :
      W j m (e ∘ σ) = W j m e := hWsym j m e σ
  have hCoeffSymm (σ : Equiv.Perm (Fin m)) :
      control.coefficient m (eE ∘ σ) = control.coefficient m eE := by
    change Wuv m (fun i => (eE (σ i)).1) +
        ∑' j, W j m (fun i => (eE (σ i)).1) =
      Wuv m (fun i => (eE i).1) + ∑' j, W j m (fun i => (eE i).1)
    have he : (fun i => (eE (σ i)).1) = e ∘ σ := by funext i; rfl
    have he0 : (fun i => (eE i).1) = e := by funext i; rfl
    rw [he, he0, hUsymm σ]
    simp_rw [hWsymm]
  have hPermSum :
      (∑ σ : Equiv.Perm (Fin m), control.coefficient m (eE ∘ σ)) =
        (Nat.factorial m : ℂ) * control.coefficient m eE := by
    calc
      (∑ σ : Equiv.Perm (Fin m), control.coefficient m (eE ∘ σ)) =
          ∑ _σ : Equiv.Perm (Fin m), control.coefficient m eE :=
        Finset.sum_congr rfl fun σ _ => hCoeffSymm σ
      _ = (Nat.factorial m : ℂ) * control.coefficient m eE := by
        simp [Fintype.card_perm]
  have hNear : (fun A => (B.sourceFunctional E).limit A) =ᶠ[𝓝 0]
      control.functional.limit := by
    let r := min (B.sourceFunctional E).radius control.functional.radius
    have hr : 0 < r := lt_min (B.sourceFunctional E).radius_pos control.radius_pos
    filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) hr] with A hA
    rw [Metric.mem_ball, dist_zero_right] at hA
    have hBA : ‖A‖ < (B.sourceFunctional E).radius :=
      lt_of_lt_of_le hA (min_le_left _ _)
    have hTA : ‖A‖ < control.functional.radius :=
      lt_of_lt_of_le hA (min_le_right _ _)
    have hBseries := (B.sourceFunctional E).series_eq A hBA
    rw [hProducer.1 E] at hBseries
    simp_rw [hProducer.2 E] at hBseries
    rw [control.functional.series_eq A hTA]
    simpa only [control.functional_ultraviolet, control.functional_scaleTerm,
      coefficientRgSourceSeriesLimit] using hBseries
  have hDerivControl := control.iteratedFDeriv_limit_single m eE
  have hDeriv :
      iteratedFDeriv ℂ m (B.sourceFunctional E).limit 0
          (fun i => Pi.single (eE i) (1 : ℂ)) =
        (Nat.factorial m : ℂ) * control.coefficient m eE := by
    calc
      iteratedFDeriv ℂ m (B.sourceFunctional E).limit 0
          (fun i => Pi.single (eE i) (1 : ℂ)) =
        iteratedFDeriv ℂ m control.functional.limit 0
          (fun i => Pi.single (eE i) (1 : ℂ)) :=
        congrArg (fun Q => Q (fun i => Pi.single (eE i) (1 : ℂ)))
          ((hNear.iteratedFDeriv ℂ m).eq_of_nhds)
      _ = ∑ σ : Equiv.Perm (Fin m), control.coefficient m (eE ∘ σ) := hDerivControl
      _ = (Nat.factorial m : ℂ) * control.coefficient m eE := hPermSum
  have heval : (Subtype.val ∘ eE) = e := by funext i; rfl
  have hReadout :
      coefficientRgSourceTupleReadout (fun F => (B.sourceFunctional F).limit) e =
        (Nat.factorial m : ℂ)⁻¹ *
          iteratedFDeriv ℂ m (B.sourceFunctional E).limit 0
            (fun i => Pi.single (eE i) (1 : ℂ)) := by rfl
  have hCoeffExpand : control.coefficient m eE =
      coefficientRgSourceTupleReadout (fun F => T.uvSource (E := F)) e +
        ∑' j, coefficientRgSourceTupleReadout
          (fun F => T.shellSource (E := F) j) e := by
    change Wuv m (Subtype.val ∘ eE) +
        ∑' j, W j m (Subtype.val ∘ eE) = _
    rw [heval, ← hUread]
    have hterm (j : ℕ) : W j m e =
        coefficientRgSourceTupleReadout (fun F => T.shellSource (E := F) j) e :=
      (hLread j).symm
    simp_rw [hterm]
  have hfac : (Nat.factorial m : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  rw [hReadout, hDeriv]
  calc
    (Nat.factorial m : ℂ)⁻¹ * ((Nat.factorial m : ℂ) * control.coefficient m eE) =
        control.coefficient m eE := by field_simp [hfac]
    _ = coefficientRgSourceTupleReadout (fun F => T.uvSource (E := F)) e +
        ∑' j, coefficientRgSourceTupleReadout
          (fun F => T.shellSource (E := F) j) e := hCoeffExpand

/-- The lattice tested telescope from the native source-shell contract.
Each finite edge support supplies its own positive Taylor radius; the prepared
 response tie keeps the ultraviolet and shell functions on the same selected
trajectory. -/
theorem packet9NativeLatticeTestedTelescope_of_sourceShellByEdgeSet
    [LinearOrder FieldOccurrence] {ν : StationaryErgodicLozengeLaw}
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (B : CoefficientRgBulkSourceResponseData ν)
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (hNative : T.SourceShellSummabilityByEdgeSet)
    (hProducer : Packet9ResponseIsProducer B
      (fun E => T.uvSource (E := E)) (fun E j => T.shellSource (E := E) j)) :
    Packet9LatticeTestedTelescope B := by
  classical
  have hNativeKeep := hNative
  obtain ⟨C, c, hC, hc, W, Wuv, hWsym, hUsym, hW0, hU0,
    hWb, _, hUb, _, hexp⟩ := hNative
  have hWbound (j m : ℕ) (e : Fin m → CoefficientRgEdge) :
      ‖W j m e‖ ≤ C ^ m :=
    packet9_native_kernel_bound_of_decay hC hc (hWb j m e)
  have hUVbound (m : ℕ) (e : Fin m → CoefficientRgEdge) :
      ‖Wuv m e‖ ≤ C ^ m := by
    have h := hUb m e
    exact h.trans (mul_exp_neg_sqrt_le (by positivity) hc.le)
  have hUVexp : ∀ E, ∃ r : ℝ, 0 < r ∧
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ < r →
        HasSum (fun m => coefficientRgSourceTaylorSum m
          (fun e => Wuv m (fun i => (e i).1)) A) (T.uvSource (E := E) A) := by
    intro E
    obtain ⟨r, hr, hA⟩ := hexp E
    exact ⟨r, hr, fun A hAr => (hA A hAr).2⟩
  have hShellExp (j : ℕ) : ∀ E, ∃ r : ℝ, 0 < r ∧
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ < r →
        HasSum (fun m => coefficientRgSourceTaylorSum m
          (fun e => W j m (fun i => (e i).1)) A) (T.shellSource (E := E) j A) := by
    intro E
    obtain ⟨r, hr, hA⟩ := hexp E
    exact ⟨r, hr, fun A hAr => (hA A hAr).1 j⟩
  have hUVanalytic (E : Finset CoefficientRgEdge) :
      AnalyticAt ℂ (T.uvSource (E := E)) 0 :=
    packet9_native_analyticAt_of_symmetric_expansion
      (fun F => T.uvSource (E := F)) Wuv hC hUVbound hU0 hUsym hUVexp E
  have hShellAnalytic (j : ℕ) (E : Finset CoefficientRgEdge) :
      AnalyticAt ℂ (T.shellSource (E := E) j) 0 :=
    packet9_native_analyticAt_of_symmetric_expansion
      (fun F => T.shellSource (E := F) j) (W j) hC (hWbound j) (hW0 j)
      (hWsym j) (hShellExp j) E
  refine ⟨?_, ?_⟩
  · intro E
    constructor
    · rw [hProducer.1 E]
      exact hUVanalytic E
    · intro j
      rw [hProducer.2 E j]
      exact hShellAnalytic j E
  · intro m hm ε R S a ha k
    let A := packet9LatticeProfiles a k
    let U := fun E => (B.sourceFunctional E).ultraviolet
    let L := fun j E => (B.sourceFunctional E).scaleTerm j
    have hA : ∀ i, Summable (fun e => ‖A i e‖) :=
      fun i => packet9_latticeProfile_summable (a i) k
    have hTuple : Summable (fun e : Fin m → CoefficientRgEdge =>
        ∏ i, ‖A i (e i)‖) :=
      packet9_native_tuple_product_summable (fun i e => ‖A i e‖)
        (fun _ _ => norm_nonneg _) hA
    have hGeo : Summable (fun j : ℕ => coefficientRgSourceRatio ^ j) :=
      summable_geometric_of_lt_one coefficientRgSourceRatio_pos.le
        coefficientRgSourceRatio_lt_one
    let f (j : ℕ) (e : Fin m → CoefficientRgEdge) :=
      coefficientRgSourceTupleReadout (fun E => L j E) e * ∏ i, A i (e i)
    let bound (p : ℕ × (Fin m → CoefficientRgEdge)) :=
      C ^ m * (coefficientRgSourceRatio ^ p.1 * ∏ i, ‖A i (p.2 i)‖)
    have hBoundSummable : Summable bound := by
      have hProduct : Summable (fun p : ℕ × (Fin m → CoefficientRgEdge) =>
          coefficientRgSourceRatio ^ p.1 * ∏ i, ‖A i (p.2 i)‖) := by
        apply (summable_prod_of_nonneg
          (f := fun p : ℕ × (Fin m → CoefficientRgEdge) =>
            coefficientRgSourceRatio ^ p.1 * ∏ i, ‖A i (p.2 i)‖)
          (fun p => mul_nonneg (pow_nonneg coefficientRgSourceRatio_pos.le _)
            (Finset.prod_nonneg fun i _ => norm_nonneg _))).2
        constructor
        · intro j
          simpa using hTuple.mul_left (coefficientRgSourceRatio ^ j)
        · have hsum : Summable (fun j : ℕ => coefficientRgSourceRatio ^ j *
              (∑' e : Fin m → CoefficientRgEdge, ∏ i, ‖A i (e i)‖)) :=
            hGeo.mul_right _
          simpa only [tsum_mul_left] using hsum
      simpa [bound, mul_assoc] using hProduct.mul_left (C ^ m)
    have hLbound (j : ℕ) (m' : ℕ) (e : Fin m' → CoefficientRgEdge) :
        ‖coefficientRgSourceTupleReadout
          (fun E => T.shellSource (E := E) j) e‖ ≤
          C ^ m' * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
            Real.exp (-c * Real.sqrt
              (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e)) := by
      rw [packet9_native_tupleReadout_eq_of_symmetric_expansion
        (fun E => T.shellSource (E := E) j) (W j) hC (hWbound j) (hW0 j)
        (hWsym j) (hShellExp j) e]
      exact hWb j m' e
    have hUbound (m' : ℕ) (e : Fin m' → CoefficientRgEdge) :
        ‖coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) e‖ ≤
          C ^ m' * Real.exp (-c * Real.sqrt
            (infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e)) := by
      rw [packet9_native_tupleReadout_eq_of_symmetric_expansion
        (fun E => T.uvSource (E := E)) Wuv hC hUVbound hU0 hUsym hUVexp e]
      exact hUb m' e
    have hJointNorm : Summable (fun p : ℕ × (Fin m → CoefficientRgEdge) =>
        ‖f p.1 p.2‖) := by
      refine hBoundSummable.of_nonneg_of_le
        (fun p => norm_nonneg (f p.1 p.2)) ?_
      rintro ⟨j, e⟩
      change ‖coefficientRgSourceTupleReadout (fun E => L j E) e *
          ∏ i, A i (e i)‖ ≤
        C ^ m * (coefficientRgSourceRatio ^ j * ∏ i, ‖A i (e i)‖)
      rw [norm_mul, norm_prod]
      have hExp : Real.exp (-c * Real.sqrt
          (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e)) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have hS := Real.sqrt_nonneg
          (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e)
        nlinarith [mul_nonneg hc.le hS]
      have hrow := hLbound j m e
      rw [two_rpow_neg_three_mul_div_four] at hrow
      have hrow' : ‖coefficientRgSourceTupleReadout (fun E => L j E) e‖ ≤
          C ^ m * coefficientRgSourceRatio ^ j * Real.exp
            (-c * Real.sqrt
              (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e)) := by
        simpa only [L, hProducer.2] using hrow
      have hread : ‖coefficientRgSourceTupleReadout (fun E => L j E) e‖ ≤
          C ^ m * coefficientRgSourceRatio ^ j := by
        calc
          ‖coefficientRgSourceTupleReadout (fun E => L j E) e‖ ≤
              C ^ m * coefficientRgSourceRatio ^ j * Real.exp _ := hrow'
          _ ≤ C ^ m * coefficientRgSourceRatio ^ j * 1 := by
            exact mul_le_mul_of_nonneg_left hExp
              (mul_nonneg (pow_nonneg hC.le m)
                (pow_nonneg coefficientRgSourceRatio_pos.le j))
          _ = C ^ m * coefficientRgSourceRatio ^ j := by ring
      calc
        ‖coefficientRgSourceTupleReadout (fun E => L j E) e‖ *
            ∏ i, ‖A i (e i)‖ ≤
          (C ^ m * coefficientRgSourceRatio ^ j) *
            ∏ i, ‖A i (e i)‖ :=
          mul_le_mul_of_nonneg_right hread
            (Finset.prod_nonneg fun i _ => norm_nonneg _)
        _ = C ^ m * (coefficientRgSourceRatio ^ j *
            ∏ i, ‖A i (e i)‖) := by ring
    have hJoint : Summable (fun p : ℕ × (Fin m → CoefficientRgEdge) =>
        f p.1 p.2) := hJointNorm.of_norm
    have hUVNorm : Summable (fun e : Fin m → CoefficientRgEdge =>
        ‖coefficientRgSourceTupleReadout U e * ∏ i, A i (e i)‖) := by
      refine (hTuple.mul_left (C ^ m)).of_nonneg_of_le
        (fun e => norm_nonneg _) ?_
      intro e
      rw [norm_mul, norm_prod]
      have hExp : Real.exp (-c * Real.sqrt
          (infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e)) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have hS := Real.sqrt_nonneg
          (infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e)
        nlinarith [mul_nonneg hc.le hS]
      have hrow := hUbound m e
      have hrow' : ‖coefficientRgSourceTupleReadout U e‖ ≤
          C ^ m * Real.exp (-c * Real.sqrt
            (infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e)) := by
        simpa only [U, hProducer.1] using hrow
      have hread : ‖coefficientRgSourceTupleReadout U e‖ ≤ C ^ m := by
        calc
          ‖coefficientRgSourceTupleReadout U e‖ ≤
              C ^ m * Real.exp _ := hrow'
          _ ≤ C ^ m * 1 := mul_le_mul_of_nonneg_left hExp (by positivity)
          _ = C ^ m := by ring
      calc
        ‖coefficientRgSourceTupleReadout U e‖ * ∏ i, ‖A i (e i)‖ ≤
          C ^ m * ∏ i, ‖A i (e i)‖ :=
          mul_le_mul_of_nonneg_right hread
            (Finset.prod_nonneg fun i _ => norm_nonneg _)
        _ = C ^ m * ∏ i, ‖A i (e i)‖ := rfl
    have hUV : Packet9TaylorPairingSummable U A := hUVNorm.of_norm
    have hL : ∀ j, Packet9TaylorPairingSummable (L j) A := by
      intro j
      change Summable (fun e : Fin m → CoefficientRgEdge => f j e)
      exact hJoint.prod_factor j
    have hCumulantNorm := smoothSource_jointEdgeCumulant_summable_norm B
      (show 2 ≤ m by omega) A hA
    let g (e : Fin m → CoefficientRgEdge) :=
      (Nat.factorial m : ℂ)⁻¹ *
        ((∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ))
    have hg : Summable g := hCumulantNorm.of_norm.mul_left ((Nat.factorial m : ℂ)⁻¹)
    let u (e : Fin m → CoefficientRgEdge) :=
      coefficientRgSourceTupleReadout U e * ∏ i, A i (e i)
    have hu : Summable u := hUVNorm.of_norm
    have hPoint (e : Fin m → CoefficientRgEdge) :
        HasSum (fun j => f j e) (g e - u e) := by
      have hRead := packet9_native_readout_telescope B T hNativeKeep hProducer e
      have hShellNorm : Summable (fun j : ℕ =>
          ‖coefficientRgSourceTupleReadout (fun E => L j E) e‖) := by
        refine (hGeo.mul_left (C ^ m)).of_nonneg_of_le
          (fun j => norm_nonneg _) ?_
        intro j
        have hrow := hLbound j m e
        rw [two_rpow_neg_three_mul_div_four] at hrow
        have hExp : Real.exp (-c * Real.sqrt
            (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e)) ≤ 1 := by
          rw [← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          have hS := Real.sqrt_nonneg
            (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e)
          nlinarith [mul_nonneg hc.le hS]
        calc
          ‖coefficientRgSourceTupleReadout (fun E => L j E) e‖ ≤
              C ^ m * coefficientRgSourceRatio ^ j * Real.exp
                (-c * Real.sqrt
                  (infraredScale T.native.shell j * coefficientRgEdgeTupleDiameter e)) := by
              simpa only [L, hProducer.2] using hrow
          _ ≤ C ^ m * coefficientRgSourceRatio ^ j := by
            calc
              C ^ m * coefficientRgSourceRatio ^ j * Real.exp _ ≤
                  C ^ m * coefficientRgSourceRatio ^ j * 1 :=
                mul_le_mul_of_nonneg_left hExp
                  (mul_nonneg (pow_nonneg hC.le m)
                    (pow_nonneg coefficientRgSourceRatio_pos.le j))
              _ = C ^ m * coefficientRgSourceRatio ^ j := by ring
      have hShellSum : HasSum (fun j => coefficientRgSourceTupleReadout
          (fun E => L j E) e)
          (coefficientRgSourceTupleReadout (fun E => (B.sourceFunctional E).limit) e -
            coefficientRgSourceTupleReadout U e) := by
        have hLread (j : ℕ) : coefficientRgSourceTupleReadout
            (fun E => L j E) e =
              coefficientRgSourceTupleReadout
                (fun F => T.shellSource (E := F) j) e := by
          simp only [coefficientRgSourceTupleReadout, L, hProducer.2]
        have hUVread : coefficientRgSourceTupleReadout
            (fun E => T.uvSource (E := E)) e =
              coefficientRgSourceTupleReadout U e := by
          simp only [coefficientRgSourceTupleReadout, U, hProducer.1]
        have hValue : ∑' j, coefficientRgSourceTupleReadout (fun E => L j E) e =
            coefficientRgSourceTupleReadout (fun E => (B.sourceFunctional E).limit) e -
              coefficientRgSourceTupleReadout U e := by
          calc
            ∑' j, coefficientRgSourceTupleReadout (fun E => L j E) e =
                ∑' j, coefficientRgSourceTupleReadout
                  (fun F => T.shellSource (E := F) j) e := by
              exact tsum_congr hLread
            _ = coefficientRgSourceTupleReadout
                (fun E => (B.sourceFunctional E).limit) e -
                coefficientRgSourceTupleReadout U e := by
              rw [hRead]
              rw [hUVread]
              ring
        exact hValue ▸ hShellNorm.of_norm.hasSum
      have hFullReadout :
          coefficientRgSourceTupleReadout
            (fun E => (B.sourceFunctional E).limit) e =
            (Nat.factorial m : ℂ)⁻¹ *
              (coefficientRgEdgeCumulant ν m e : ℂ) := by
        let E := coefficientRgEdgeTupleSupport e
        let eE (i : Fin m) : E :=
          ⟨e i, mem_coefficientRgEdgeTupleSupport e i⟩
        have he (i : Fin m) : e i ∈ E :=
          mem_coefficientRgEdgeTupleSupport e i
        have hder := B.coefficient_is_source_derivative E m
          (by omega : 1 ≤ m) e he
        have hcumulant := B.cumulant_eq m (by omega : 1 ≤ m) e
        have hreadout : coefficientRgSourceTupleReadout
            (fun F => (B.sourceFunctional F).limit) e =
              (Nat.factorial m : ℂ)⁻¹ *
                iteratedFDeriv ℂ m (B.sourceFunctional E).limit 0
                  (fun i => Pi.single (eE i) 1) := by rfl
        rw [hreadout, ← hder, hcumulant]
      have hPoint' := hShellSum.mul_left (∏ i, A i (e i))
      have hPoint'' : HasSum (fun j => f j e) (g e - u e) := by
        convert hPoint' using 1
        · funext j
          simp [f, mul_comm]
        · rw [hFullReadout]
          simp only [g, u]
          ring
      exact hPoint''
    have hExchange := packet9_native_joint_shell_exchange hJoint hPoint hg hu
    have hSeries := hExchange.mul_left (Nat.factorial m : ℂ)
    have hFinal :
        (Nat.factorial m : ℂ) * (∑' e, g e - ∑' e, u e) =
          (∑' e : Fin m → CoefficientRgEdge,
            (∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ)) -
            packet9TaylorPairing U A := by
      rw [show (∑' e, g e) = (Nat.factorial m : ℂ)⁻¹ *
          ∑' e, (∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ) by
            simp only [g, tsum_mul_left]]
      rw [packet9TaylorPairing]
      simp only [u]
      have hfac : (Nat.factorial m : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero m
      field_simp [hfac]
    have hSeries' : HasSum (fun j => packet9TaylorPairing (L j) A)
        ((∑' e : Fin m → CoefficientRgEdge,
          (∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ)) -
          packet9TaylorPairing U A) := by
      have hterms (j : ℕ) : packet9TaylorPairing (L j) A =
          (Nat.factorial m : ℂ) * ∑' e, f j e := by rfl
      simpa only [hterms, hFinal] using hSeries
    exact ⟨hUV, hL, hSeries'⟩

/-- The precise native Taylor bound still needed on the selected stopped
trace: every selected trajectory eventually satisfies the support-indexed
 UV and shell Taylor contract. This is an input contract; no selected-run
producer is asserted here. -/
def Packet9SelectedNativeSourceShellByEdgeSetOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  Packet8AtomicEventuallyOn P (fun A _ =>
    A.trajectory.SourceShellSummabilityByEdgeSet)

/-- The prepared response and native support-indexed Taylor contract
assemble on the same selected stopped trace (the proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]). -/
theorem packet9NativeLatticeTestedTelescopeOn_of_preparedTerms_and_edgeSet
    [LinearOrder FieldOccurrence] {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrepared : Packet8AtomicEventuallyOn P (fun A _ =>
      ∃ R : HmsosCanonicalAnalyticBulkResponse,
        (∀ E, (R.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
        ∀ E j, (R.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j))
    (hNative : Packet9SelectedNativeSourceShellByEdgeSetOn P) :
    Packet8AtomicEventuallyOn P (fun A _ =>
      ∃ B : CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property),
        Packet9ResponseIsProducer B
          (fun E => A.trajectory.uvSource (E := E))
          (fun E j => A.trajectory.shellSource (E := E) j) ∧
        Packet9LatticeTestedTelescope B) := by
  filter_upwards [packet9SelectedResponseProducerOn_of_preparedTerms P hPrepared,
    hNative] with β₀ hResponseAt hTaylorAt
  intro hbase
  have hResponse := hResponseAt hbase
  have hTaylor := hTaylorAt hbase
  dsimp only [Packet8AtomicAtOn] at hResponse hTaylor ⊢
  intro β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ (β := β) (x := x) (y := y) hβ hb hx
  obtain ⟨B, hProducer⟩ := hResponse β hβ hb x y hx
  have hNative := hTaylor β hβ hb x y hx
  exact ⟨B, hProducer,
    packet9NativeLatticeTestedTelescope_of_sourceShellByEdgeSet B A.trajectory
      hNative hProducer⟩

/-- The native physical shell is the normalized source-only increment applied
to the compensated interaction and the ordered Taylor sum of corrected
endpoints (§5.4.1 [`sec:infrared-scales`]; Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem Packet8NativeTrajectoryAt.shellSource_eq_normalized_correctedTaylor
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    [LinearOrder FieldOccurrence]
    (T : Packet8NativeTrajectoryAt hb hx w d) {E : Finset CoefficientRgEdge}
    (j : ℕ) (A : CoefficientRgFiniteSource E) :
    T.shellSource j A =
      sourceRGSourceOnlyScaleTerm T.native T.shells T.prescription T.compensated
        (fun X n α p => ∑' m : ℕ, coefficientRgSourceTaylorSum (m + 1)
          (fun e => T.correctedSource (List.ofFn fun i => (e i).val) n α p) X) j A := by
  rfl

end TiltedIsing.Impl.RG.Weak51

end

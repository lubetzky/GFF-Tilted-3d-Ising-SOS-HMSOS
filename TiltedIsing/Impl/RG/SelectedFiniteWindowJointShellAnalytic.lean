-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSeedCoeffUVBridge
import all TiltedIsing.Impl.Reference.C3QuarticFiniteHolomorphy
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleShell
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Joint analyticity of the fixed-period scalar shell -/

public section

open Filter
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters Packet7R1

attribute [local instance] finiteHolomorphyFinite finiteHolomorphyRing finiteHolomorphyAlgebra
  finiteHolomorphyAddGroup finiteHolomorphySMul

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem jointShell_smul {m : ℕ} {x₀ : X} {a : X → ℂ} {V : X → Alg m}
    (ha : AnalyticAt ℂ a x₀) (hV : AnalyticAt ℂ V x₀) :
    AnalyticAt ℂ (fun t => a t • V t) x₀ := by
  let M := (Algebra.linearMap ℂ (Alg m)).toContinuousLinearMap
  have hM : AnalyticAt ℂ (fun t => algebraMap ℂ (Alg m) (a t)) x₀ :=
    (M.analyticAt (a x₀)).comp ha
  have he : (fun t => a t • V t) = fun t => algebraMap ℂ (Alg m) (a t) * V t :=
    funext fun t => Algebra.smul_def (a t) (V t)
  rw [he]
  exact hM.fun_mul hV

private theorem jointShell_read {m : ℕ} {x₀ : X} {V : X → Alg m}
    (hV : AnalyticAt ℂ V x₀) (l : Alg m →ₗ[ℂ] ℂ) :
    AnalyticAt ℂ (fun t => l (V t)) x₀ :=
  (l.toContinuousLinearMap.analyticAt (V x₀)).comp hV

private theorem jointShell_varyingLinear {m : ℕ} {x₀ : X} {V : X → Alg m}
    (hV : AnalyticAt ℂ V x₀) {F : X → Alg m →ₗ[ℂ] Alg m}
    (hF : ∀ S, AnalyticAt ℂ (fun t => F t (basis m S)) x₀) :
    AnalyticAt ℂ (fun t => F t (V t)) x₀ := by
  have he (t : X) : F t (V t) = ∑ S, (basis m).coord S (V t) • F t (basis m S) := by
    conv_lhs => rw [← (basis m).sum_repr (V t)]
    simp only [map_sum, map_smul, Module.Basis.coord_apply]
  simp only [he]
  exact Finset.univ.analyticAt_fun_sum fun S _ =>
    jointShell_smul (jointShell_read hV ((basis m).coord S)) (hF S)

private theorem jointShell_prepare (P : GMT20Parameters) (c L : ℝ) {x₀ : X}
    {V : X → Alg (irDim c L)} {z : X → ℂ} (hV : AnalyticAt ℂ V x₀)
    (hz : AnalyticAt ℂ z x₀) (hField : 1 + z x₀ ≠ 0) :
    AnalyticAt ℂ (fun t => gmt20NativeShellInput P c L (z t) (V t)) x₀ := by
  let K (t : X) := localQuadratic c L (fun _ => 0) (fun w =>
    (z t * Complex.I * P.sqrtDisc, -z t * ((w : ℤ) : ℂ) * P.sqrtDisc))
  have hK : AnalyticAt ℂ K x₀ := by
    unfold K localQuadratic
    refine jointShell_smul (analyticAt_const (v := ((L : ℂ) ^ 2)⁻¹)) ?_
    apply Finset.analyticAt_fun_sum
    intro n _
    apply Finset.analyticAt_fun_sum
    intro w _
    apply jointShell_smul _ (analyticAt_const (v := phiMode c L true n w * phiMode c L false n w))
    exact (analyticAt_const.add (analyticAt_const.mul ((hz.mul analyticAt_const).mul
      analyticAt_const))).add (analyticAt_const.mul ((hz.neg.mul analyticAt_const).mul
      analyticAt_const))
  have hInv : AnalyticAt ℂ (fun t => (1 + z t)⁻¹) x₀ :=
    (analyticAt_const.add hz).inv hField
  change AnalyticAt ℂ (fun t => rescaleEven (1 + z t)⁻¹ (V t - K t)) x₀
  apply jointShell_varyingLinear (F := fun t => rescaleEven (1 + z t)⁻¹) (hV.sub hK)
  intro S
  simp only [rescaleEven, Module.Basis.constr_basis]
  exact jointShell_smul (hInv.fun_pow _) (analyticAt_const (v := basis _ S))

private theorem jointShell_shellWeight (P : GMT20Parameters) (c L : ℝ) (j : ℕ)
    {x₀ : X} {V : X → Alg (irDim c L)} {z : X → ℂ} (hV : AnalyticAt ℂ V x₀)
    (hz : AnalyticAt ℂ z x₀) (hField : 1 + z x₀ ≠ 0)
    (hCov : ∀ q : ℝ × ℝ, 1 + z x₀ * (P.irCutoff c j q : ℂ) ≠ 0) :
    AnalyticAt ℂ (fun t => partialWick (P.shellCovariance c L j (z t))
      (expTrunc (substitute (gmt20NativeShellInput P c L (z t) (V t))))) x₀ := by
  have hIn := jointShell_prepare P c L hV hz hField
  let T := (substitute (m := irDim c L)).toLinearMap.toContinuousLinearMap
  have hSub := (T.analyticAt _).comp hIn
  have hExp : AnalyticAt ℂ (fun t => expTrunc
      (substitute (gmt20NativeShellInput P c L (z t) (V t)))) x₀ := by
    unfold expTrunc
    exact Finset.analyticAt_fun_sum _ fun k _ => jointShell_smul (analyticAt_const (v := (k.factorial : ℂ)⁻¹)) (hSub.fun_pow k)
  have hC (i : Fin (irDim c L)) :
      AnalyticAt ℂ (fun t => P.shellCovariance c L j (z t) i) x₀ := by
    unfold GMT20Parameters.shellCovariance absorbedShell
    exact (analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.add hz)).div
      (analyticAt_const.add (hz.mul analyticAt_const)) (hCov _))).div_const
  apply jointShell_varyingLinear (F := fun t => partialWick (P.shellCovariance c L j (z t))) hExp
  intro S
  simp only [partialWick, Module.Basis.constr_basis]
  split_ifs
  · exact jointShell_smul (Finset.analyticAt_fun_prod _ fun i _ => hC i) analyticAt_const
  · exact analyticAt_const

/-- At a common zero-source input, the scalar shell is analytic jointly in
the ratios and both UV coordinate tables. Every vacuum guard is imposed
on the integrated weight of the same zero-source recursion. -/
theorem shellMap_analyticAt_of_ratio_and_vacuum
    (P : GMT20Parameters) (c L : ℝ) (j : ℕ) (z : Fin (j+1) → ℂ) (u : UVCoords c L)
    (hz : ∀ k, ‖z k‖ ≤ 1/2) :
    let Y k V := integrate (P.shellCovariance c L k (z ⟨min k j, by omega⟩))
      (gmt20NativeShellInput P c L (z ⟨min k j, by omega⟩) V)
    let V k := Nat.rec (motive := fun _ => Alg (irDim c L))
      (∑ S, u S • basis _ S) (fun k v => logNormalized (Y k v)) k
    (∀ k ≤ j, scalarPart (Y k (V k)) ≠ 0) →
      AnalyticAt ℂ (shellMap P c L j) ((z,u),u) := by
  intro Y V hVac
  let E := ((Fin (j+1) → ℂ) × UVCoords c L) × UVCoords c L
  let x₀ : E := ((z,u),u)
  let Z (k : ℕ) (x : E) := x.1.1 ⟨min k j, by omega⟩
  let U (k : ℕ) (x : E) := gmt20NativeShellInput P c L (Z k x)
  let W (k : ℕ) (x : E) v := integrate (P.shellCovariance c L k (Z k x)) (U k x v)
  let A (k : ℕ) (a : E → UVCoords c L) (x : E) :=
    Nat.rec (motive := fun _ => Alg (irDim c L))
      (∑ S, a x S • basis _ S) (fun i v => logNormalized (W i x v)) k
  have hRatios : AnalyticAt ℂ (fun x : E => x.1.1) x₀ :=
    analyticAt_fst.comp analyticAt_fst
  have hZ (k : ℕ) : AnalyticAt ℂ (Z k) x₀ :=
    analyticAt_pi_iff.mp hRatios ⟨min k j, by omega⟩
  have hDen (k : ℕ) (b : ℝ) (hb : b ∈ Set.Icc 0 1) : 1 + Z k x₀ * (b : ℂ) ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1]
    exact (mul_le_mul (hz _) hb.2 hb.1 (by norm_num)).trans_lt (by norm_num)
  have hField (k : ℕ) : 1 + Z k x₀ ≠ 0 := by
    simpa using hDen k 1 (by simp)
  have hWeight (k : ℕ) {v : E → Alg (irDim c L)} (hv : AnalyticAt ℂ v x₀) :
      AnalyticAt ℂ (fun x => W k x (v x)) x₀ :=
    jointShell_shellWeight P c L k hv (hZ k) (hField k)
      (fun q => hDen k _ (P.irCutoff_mem c k q))
  have hRun (a : E → UVCoords c L) (ha : AnalyticAt ℂ a x₀) (hu : a x₀ = u) :
      ∀ k ≤ j, AnalyticAt ℂ (A k a) x₀ ∧ A k a x₀ = V k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Finset.analyticAt_fun_sum _ (fun S _ => jointShell_smul ?_ analyticAt_const), ?_⟩
      · exact analyticAt_pi_iff.mp ha S
      · change (∑ S, a x₀ S • basis _ S) = ∑ S, u S • basis _ S
        rw [hu]
    | succ k ih =>
      intro hk
      obtain ⟨hAk, hEq⟩ := ih (Nat.le_of_succ_le hk)
      have hY := hWeight k hAk
      have hV₀ : scalarPart (W k x₀ (A k a x₀)) ≠ 0 := by
        rw [hEq]
        exact hVac k (Nat.le_of_succ_le hk)
      have hn := (jointShell_smul ((jointShell_read hY scalarPart).inv hV₀) hY).sub
        (analyticAt_const (v := (1 : Alg (irDim c L))))
      refine ⟨?_, ?_⟩
      · change AnalyticAt ℂ (fun x => logNormalized (W k x (A k a x))) x₀
        unfold logNormalized
        exact Finset.analyticAt_fun_sum _ fun n _ =>
          jointShell_smul analyticAt_const (hn.fun_pow (n+1))
      · change logNormalized (W k x₀ (A k a x₀)) = logNormalized (Y k (V k))
        rw [hEq]
  obtain ⟨hRight, hRight₀⟩ := hRun Prod.snd analyticAt_snd rfl j le_rfl
  obtain ⟨hLeft, hLeft₀⟩ := hRun (fun x => x.1.2)
    (analyticAt_snd.comp analyticAt_fst) rfl j le_rfl
  have hLeftVac : scalarPart (W j x₀ (A j (fun x => x.1.2) x₀)) ≠ 0 := by
    rw [hLeft₀]
    exact hVac j le_rfl
  have hRatio := (jointShell_read (hWeight j hRight) scalarPart).div
    (jointShell_read (hWeight j hLeft) scalarPart) hLeftVac
  have hLog := hRatio.clog (by
    change scalarPart (W j x₀ (A j Prod.snd x₀)) /
      scalarPart (W j x₀ (A j (fun x => x.1.2) x₀)) ∈ Complex.slitPlane
    rw [hRight₀]
    change scalarPart (Y j (V j)) / scalarPart (Y j (V j)) ∈ Complex.slitPlane
    rw [div_self (hVac j le_rfl)]
    exact Complex.one_mem_slitPlane)
  exact hLog.sub (jointShell_read (jointShell_prepare P c L hRight (hZ j) (hField j))
    scalarPart)

/-- Joint shell analyticity holds at the signed trajectory with the
given ratio prefix and its own integrated vacua. -/
theorem shellMap_analyticAt_of_signedVacua
    (P : GMT20Parameters) (c g L : ℝ) (j : ℕ) {m : ℕ} (F : Fourier m) (z : ℕ → ℂ)
    (hRatio : ∀ k ≤ j, ‖z k‖ ≤ 1/2) :
    let u₀ : UVCoords c L := fun S => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L 0)
    (∀ k ≤ j, scalarPart (integrate (P.shellCovariance c L k (z k))
      (gmt20NativeShellInput P c L (z k)
        (gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian g z F k L 0))) ≠ 0) →
    AnalyticAt ℂ (shellMap P c L j) ((fun k => z k, u₀), u₀) := by
  intro u₀ hVac
  let Y k v := integrate (P.shellCovariance c L k (z (min k j)))
    (gmt20NativeShellInput P c L (z (min k j)) v)
  let V k := Nat.rec (motive := fun _ => Alg (irDim c L))
    (∑ S, u₀ S • basis _ S) (fun k v => logNormalized (Y k v)) k
  have hV (k : ℕ) (hk : k ≤ j) : V k =
      gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian g z F k L 0 := by
    induction k with
    | zero => exact (basis _).sum_repr _
    | succ k ih =>
      change logNormalized (Y k (V k)) = _
      rw [ih (Nat.le_of_succ_le hk)]
      simp only [Y, min_eq_left (Nat.le_of_succ_le hk)]
      rfl
  refine shellMap_analyticAt_of_ratio_and_vacuum P c L j (fun k => z k) u₀
    (fun k => hRatio k (Nat.le_of_lt_succ k.isLt)) ?_
  change ∀ k ≤ j, scalarPart (Y k (V k)) ≠ 0
  intro k hk
  rw [hV k hk]
  simpa only [Y, min_eq_left hk] using hVac k hk

/-- The native receiving vacua guard the signed trajectory with the
native ratio prefix. -/
theorem shellMap_analyticAt_of_nativeVacua
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ) {m : ℕ} (F : Fourier m)
    (hRatio : ∀ k ≤ j, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/2)
    (hVac : ∀ k ≤ j, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let u₀ : UVCoords c L := fun S => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L 0)
    AnalyticAt ℂ (shellMap P c L j) ((fun k => nativeStepRatio D (g : ℂ) k, u₀), u₀) := by
  intro c P u₀
  let z := gmt20NativeScalarRatios P packet7C3UVProfile c packet7Gaussian (g : ℂ)
  refine shellMap_analyticAt_of_signedVacua P c g L j F z hRatio ?_
  intro k hk
  rw [gmt20SignedPotential_zero]
  exact hVac k hk

/-- The fixed-period cutoff limit uses the signed recursion at the
ratios selected after cutoff removal at that period. -/
theorem shell_tendsto_of_uvJets_and_signedVacua
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (j : ℕ) {m : ℕ}
    (F : Fourier m) (z : ℕ → ℂ) (hRatio : ∀ k ≤ j, ‖z k‖ ≤ 1/2) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let w (M : ℕ) : Window := ⟨D,L,hL,M⟩
    let uM M t : UVCoords c L := fun S => (basis _).coord S (logNormalized (W (w M) g F 0 t))
    let u t : UVCoords c L := fun S => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)
    let v (i : Fin m) := Pi.single i (1 : ℂ)
    (∀ k ≤ j, scalarPart (integrate (P.shellCovariance c L k (z k))
      (gmt20NativeShellInput P c L (z k)
        (gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian g z F k L 0))) ≠ 0) →
    (∀ k ≤ j, Tendsto (fun M => zAt (w M) g k) atTop (𝓝 (z k))) →
    (∀ᶠ M in atTop, scalarPart (W (w M) g F 0 0) ≠ 0) →
    AnalyticAt ℂ u 0 →
    Tendsto (fun M => uM M 0) atTop (𝓝 (u 0)) →
    (∀ (b : OrderedFinpartition m) (i : Fin b.length),
      Tendsto (fun M => iteratedFDeriv ℂ (b.partSize i) (uM M) 0 (v ∘ b.emb i))
        atTop (𝓝 (iteratedFDeriv ℂ (b.partSize i) u 0 (v ∘ b.emb i)))) →
    Tendsto (fun M => gmt20MixedDerivative (shell (w M) g F j)) atTop
      (𝓝 (gmt20MixedDerivative
        (gmt20SignedShellScalar P packet7C3UVProfile c packet7Gaussian g z F j L))) := by
  intro c P w uM u v hVac hz hFinite hUV hValue hJets
  exact shell_tendsto_of_uvJets D g L hL j F z hz
    (hFinite.mono fun M hM => uvCoords_analytic_of_vacuum (w M) g F hM)
    hUV hValue hJets (shellMap_analyticAt_of_signedVacua P c g L j F z hRatio hVac)

/-- The cutoff limit of the signed scalar readout follows from the UV
subjets and the native guards along the same ratio prefix. -/
theorem packet9ShellReadout_tendsto_of_uvJets_and_nativeVacua
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (j : ℕ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hRatio : ∀ k ≤ j, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/2)
    (hVac : ∀ k ≤ j, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let w (M : ℕ) : Window := ⟨D,L,hL,M⟩
    let uM M t : UVCoords c L := fun S => (basis _).coord S (logNormalized (W (w M) g F 0 t))
    let u t : UVCoords c L := fun S => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)
    let v (i : Fin m) := Pi.single i (1 : ℂ)
    (∀ k ≤ j, Tendsto (fun M => zAt (w M) g k) atTop
      (𝓝 (nativeStepRatio D (g : ℂ) k))) →
    (∀ᶠ M in atTop, scalarPart (W (w M) g F 0 0) ≠ 0) →
    AnalyticAt ℂ u 0 →
    Tendsto (fun M => uM M 0) atTop (𝓝 (u 0)) →
    (∀ (b : OrderedFinpartition m) (i : Fin b.length),
      Tendsto (fun M => iteratedFDeriv ℂ (b.partSize i) (uM M) 0 (v ∘ b.emb i))
        atTop (𝓝 (iteratedFDeriv ℂ (b.partSize i) u 0 (v ∘ b.emb i)))) →
    Tendsto (fun M => gmt20MixedDerivative (shell (w M) g F j)) atTop
      (𝓝 (packet9ShellScalarAt D g J j L)) := by
  intro c P F w uM u v hz hFinite hUV hValue hJets
  exact packet9ShellReadout_tendsto_of_uvJets D g L hL j J hz
    (hFinite.mono fun M hM => uvCoords_analytic_of_vacuum (w M) g F hM)
    hUV hValue hJets (shellMap_analyticAt_of_nativeVacua D g L j F hRatio hVac)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

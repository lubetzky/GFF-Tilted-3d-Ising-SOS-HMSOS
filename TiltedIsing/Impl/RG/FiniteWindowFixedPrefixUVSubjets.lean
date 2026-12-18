-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixUVJets
public import TiltedIsing.Impl.RG.FiniteWindowSeedCoeffUVBridge
public import TiltedIsing.Impl.RG.ReferenceRunFourSource
public import TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
public import TiltedIsing.Impl.RG.UVSupportedProfileGerms
import TiltedIsing.Impl.RG.UVFiniteProfileReadout
import Mathlib.Tactic

/-! # Fixed-period convergence of UV coordinate subjets

The fixed-period coordinate limit also controls each ordered block of source directions. We
restrict the labelled profile family to that block and pull its source amplitudes back along the
block embedding. This keeps the limiting UV potential at the same period throughout
(the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
-/

@[expose] public section

open Filter
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private noncomputable def orderedBlockAmplitudeMap {m k : ℕ}
    (e : Fin k → Fin m) (he : Function.Injective e) :
    (Fin k → ℂ) →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    ∑ q : Fin k, (if e q = j then (1 : ℂ) else 0) • ContinuousLinearMap.proj q

private theorem orderedBlockAmplitudeMap_zero {m k : ℕ}
    (e : Fin k → Fin m) (he : Function.Injective e) :
    orderedBlockAmplitudeMap e he 0 = 0 := by
  ext j
  simp [orderedBlockAmplitudeMap]

private theorem orderedBlockAmplitudeMap_apply {m k : ℕ}
    (e : Fin k → Fin m) (he : Function.Injective e) (t : Fin k → ℂ) (j : Fin m) :
    orderedBlockAmplitudeMap e he t j =
      ∑ q : Fin k, (if e q = j then (1 : ℂ) else 0) • t q := by
  simp only [orderedBlockAmplitudeMap, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

private theorem orderedBlockAmplitudeMap_single {m k : ℕ}
    (e : Fin k → Fin m) (he : Function.Injective e) (q : Fin k) :
    orderedBlockAmplitudeMap e he (Pi.single q (1 : ℂ)) = Pi.single (e q) 1 := by
  funext j
  rw [orderedBlockAmplitudeMap_apply]
  simp [Pi.single_apply, eq_comm]

private theorem signedUVSourceTerm_orderedBlock
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (L : ℝ) (N : ℤ)
    {m k : ℕ} (F : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (e : Fin k → Fin m) (he : Function.Injective e) (t : Fin k → ℂ) :
    gmt20SignedUVSourceTerm P χUV L N F
        (orderedBlockAmplitudeMap e he t) =
      gmt20SignedUVSourceTerm P χUV L N (F ∘ e) t := by
  classical
  unfold gmt20SignedUVSourceTerm
  calc
    _ = ∑ j : Fin m,
        (∑ q : Fin k, (if e q = j then (1 : ℂ) else 0) • t q) •
          gmt20NativeProfileInsertion P χUV L N (F j) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [orderedBlockAmplitudeMap_apply]
    _ = ∑ q : Fin k, ∑ j : Fin m,
          ((if e q = j then (1 : ℂ) else 0) • t q) •
            gmt20NativeProfileInsertion P χUV L N (F j) := by
            simp_rw [Finset.sum_smul]
            exact Finset.sum_comm
    _ = ∑ q : Fin k, t q • gmt20NativeProfileInsertion P χUV L N (F (e q)) := by
            apply Finset.sum_congr rfl
            intro q hq
            rw [Finset.sum_eq_single (e q)]
            · simp
            · intro j hj hje
              have hqj : e q ≠ j := Ne.symm hje
              simp [hqj]
            · simp
    _ = gmt20SignedUVSourceTerm P χUV L N (F ∘ e) t := by
            simp [gmt20SignedUVSourceTerm, Function.comp_apply]

private theorem signedUVWeight_orderedBlock
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ)
    {m k : ℕ} (F : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (e : Fin k → Fin m) (he : Function.Injective e) (t : Fin k → ℂ) :
    gmt20SignedUVWeight P χUV c v g F L N (orderedBlockAmplitudeMap e he t) =
      gmt20SignedUVWeight P χUV c v g (F ∘ e) L N t := by
  unfold gmt20SignedUVWeight
  rw [signedUVSourceTerm_orderedBlock P χUV L N F e he t]

private theorem signedUVPotential_orderedBlock
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ)
    {m k : ℕ} (F : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (e : Fin k → Fin m) (he : Function.Injective e) (t : Fin k → ℂ) :
    gmt20SignedUVPotential P χUV c v g (F ∘ e) L t =
      gmt20SignedUVPotential P χUV c v g F L (orderedBlockAmplitudeMap e he t) := by
  apply gmt20SignedUVPotential_congr_source P χUV
    (orderedBlockAmplitudeMap e he) ?_ c v g L t
  intro L' N t'
  exact (signedUVSourceTerm_orderedBlock P χUV L' N F e he t').symm

private theorem mixedDerivative_coord_comp_orderedBlock
    {m k : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (f : (Fin m → ℂ) → X) (hf : AnalyticAt ℂ f 0)
    (coord : X →L[ℂ] ℂ) (A : (Fin k → ℂ) →L[ℂ] (Fin m → ℂ))
    (e : Fin k → Fin m)
    (hA0 : A 0 = 0)
    (hAsingle : ∀ q : Fin k, A (Pi.single q (1 : ℂ)) = Pi.single (e q) 1) :
    gmt20MixedDerivative (fun t => coord (f (A t))) =
      coord (iteratedFDeriv ℂ k f 0 (fun q => Pi.single (e q) 1)) := by
  classical
  obtain ⟨r, hr, hAnalytic⟩ := hf.exists_ball_analyticOnNhd
  let U : Set (Fin m → ℂ) := Metric.ball 0 r
  let V := A ⁻¹' U
  have hUopen : IsOpen U := by simpa [U] using Metric.isOpen_ball (x := (0 : Fin m → ℂ))
  have hUdiff : UniqueDiffOn ℂ U := hUopen.uniqueDiffOn
  have hVopen : IsOpen V := hUopen.preimage A.continuous
  have hVdiff : UniqueDiffOn ℂ V := hVopen.uniqueDiffOn
  have h0U : (0 : Fin m → ℂ) ∈ U := by simp [U, hr]
  have h0V : (0 : Fin k → ℂ) ∈ V := by simp [V, U, hA0, hr]
  have hfU : ContDiffOn ℂ k f U := hAnalytic.contDiffOn hUdiff
  have hfAtA0 : ContDiffAt ℂ ⊤ f (A 0) := by simpa [hA0] using hf.contDiffAt
  have hfA : ContDiffAt ℂ ⊤ (fun t : Fin k → ℂ => f (A t)) 0 :=
    hfAtA0.comp 0 A.contDiff.contDiffAt
  have hfA_k : ContDiffAt ℂ k (fun t : Fin k → ℂ => f (A t)) 0 := hfA.of_le le_top
  have hf_k : ContDiffAt ℂ k f 0 := hf.contDiffAt.of_le le_top
  have hRight := A.iteratedFDerivWithin_comp_right (n := k) (f := f)
    hfU hUdiff hVdiff (x := (0 : Fin k → ℂ)) (by simpa [V, U, hA0, hr]) le_rfl
  have hRightFn := hRight
  change iteratedFDerivWithin ℂ k (fun t : Fin k → ℂ => f (A t)) V 0 =
    (iteratedFDerivWithin ℂ k f U (A 0)).compContinuousLinearMap (fun _ => A) at hRightFn
  have hWithinV := iteratedFDerivWithin_eq_iteratedFDeriv hVdiff hfA_k h0V
  have hWithinU := iteratedFDerivWithin_eq_iteratedFDeriv hUdiff hf_k h0U
  rw [hWithinV] at hRightFn
  rw [hA0, hWithinU] at hRightFn
  let dirs : Fin k → Fin k → ℂ := fun q => Pi.single q (1 : ℂ)
  have hDir := congrArg (fun T => T dirs) hRightFn
  have hEval := coord.iteratedFDeriv_comp_left (i := k) hfA le_top
  change iteratedFDeriv ℂ k (fun t : Fin k → ℂ => coord (f (A t))) 0 =
    coord.compContinuousMultilinearMap
      (iteratedFDeriv ℂ k (fun t : Fin k → ℂ => f (A t)) 0) at hEval
  have hEvalDir := congrArg (fun T => T dirs) hEval
  have hA_dirs : (fun q => A (dirs q)) = (fun q => Pi.single (e q) (1 : ℂ)) := by
    funext q
    change A (Pi.single q (1 : ℂ)) = Pi.single (e q) 1
    exact hAsingle q
  calc
    gmt20MixedDerivative (fun t => coord (f (A t))) =
        coord ((iteratedFDeriv ℂ k (fun t : Fin k → ℂ => f (A t)) 0) dirs) := by
          simpa only [gmt20MixedDerivative, dirs, Function.comp_apply,
            ContinuousLinearMap.compContinuousMultilinearMap_coe] using hEvalDir
    _ = coord (iteratedFDeriv ℂ k f 0 (fun q => Pi.single (e q) 1)) := by
          rw [hDir]
          simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
          rw [hA_dirs]

private theorem signedUVPotential_coord_eq_lim
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ)
    {m : ℕ} (F : Fin m → ℤˣ → ℝ × ℝ → ℂ) (t : Fin m → ℂ)
    (S : Finset (Fin (4 * irDim c L))) :
    (basis _).coord S (gmt20SignedUVPotential P χUV c v g F L t) =
      limUnder atTop (fun N : ℤ =>
        (basis _).repr (logNormalized (gmt20SignedUVWeight P χUV c v g F L N t)) S) := by
  unfold gmt20SignedUVPotential
  rw [map_sum, Finset.sum_eq_single S]
  · simp [Module.Basis.coord_apply]
  · intro T hT hTS
    simp [Module.Basis.coord_apply, hTS]
  · simp

private theorem gmt20MixedDerivative_eq_zero_of_local_const
    {m : ℕ} (hm : 0 < m) (f : (Fin m → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0)
    (c : ℂ) (hlocal : f =ᶠ[𝓝 0] fun _ => c) (hzero : f 0 = c) :
    gmt20MixedDerivative f = 0 := by
  have hlocal' : f =ᶠ[𝓝[Set.univ] (0 : Fin m → ℂ)] (fun _ => c) := by
    simpa using hlocal
  have hWithin := hlocal'.iteratedFDerivWithin_eq (𝕜 := ℂ) hzero m
  have hUnique : UniqueDiffOn ℂ (Set.univ : Set (Fin m → ℂ)) := uniqueDiffOn_univ
  have hmTop : (m : WithTop ℕ∞) ≤ ⊤ := le_top
  have hfM : ContDiffAt ℂ m f 0 := hf.contDiffAt.of_le hmTop
  have hcM : ContDiffAt ℂ m (fun _ : Fin m → ℂ => c) 0 :=
    contDiffAt_const.of_le hmTop
  have hF : iteratedFDerivWithin ℂ m f Set.univ 0 = iteratedFDeriv ℂ m f 0 :=
    iteratedFDerivWithin_eq_iteratedFDeriv hUnique hfM (Set.mem_univ _)
  have hC : iteratedFDerivWithin ℂ m (fun _ : Fin m → ℂ => c) Set.univ 0 =
      iteratedFDeriv ℂ m (fun _ : Fin m → ℂ => c) 0 :=
    iteratedFDerivWithin_eq_iteratedFDeriv hUnique hcM (Set.mem_univ _)
  have hConst := iteratedFDeriv_const_of_ne (𝕜 := ℂ) (E := Fin m → ℂ)
    (F := ℂ) (n := m)
    (Nat.ne_of_gt hm) c
  have hConst0 := congrFun hConst (0 : Fin m → ℂ)
  have hIter : iteratedFDeriv ℂ m f 0 = 0 := by
    calc
      iteratedFDeriv ℂ m f 0 = iteratedFDerivWithin ℂ m f Set.univ 0 := hF.symm
      _ = iteratedFDerivWithin ℂ m (fun _ => c) Set.univ 0 := hWithin
      _ = iteratedFDeriv ℂ m (fun _ => c) 0 := hC
      _ = 0 := by simpa using hConst0
  have hDirs := congrArg (fun T => T (fun q => Pi.single q (1 : ℂ))) hIter
  simpa [gmt20MixedDerivative] using hDirs

/-- The fixed-period finite-window UV coordinate derivatives converge on every block of an
ordered partition and every nonempty exterior coordinate. The finite-window and limiting analytic
germs are the analytic inputs already used by the shell readout; the derivative convergence
follows from the fixed-period coordinate-prefix theorem by restriction to each block. -/
theorem packet9_finiteWindow_fixedPeriodUVSubjets_tendsto_of_analyticity
    (D : AdaptedInfraredCutoffData) {σ : ℝ≥0}
    (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w p σ) :
    ∀ {L : ℝ} (hL : 0 < L), 1 ≤ (packet7InitialRadius D / 2) * L →
        ∀ {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)},
          Packet9FourierSupportedIn r J →
          ∀ g : ℝ, ‖(g : ℂ)‖₊ < σ →
            let c := packet7InitialRadius D
            let P := packet7C3Parameters D
            let F := packet9BareProfileFourier J (packet9InitialDensity D g)
            let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
            let I := {S : Finset (Fin (4 * irDim c L)) // S.Nonempty}
            let uM (M : ℕ) : (Fin m → ℂ) → UVCoords c L := fun t => fun S =>
              (basis _).coord S (logNormalized (W (w M) g F 0 t))
            let u : (Fin m → ℂ) → UVCoords c L := fun t => fun S =>
              (basis _).coord S
                (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian
                  (g : ℂ) F L t)
            let v (i : Fin m) := Pi.single i (1 : ℂ)
            let I := {S : Finset (Fin (4 * irDim c L)) // S.Nonempty}
            (∀ᶠ M : ℕ in atTop, AnalyticAt ℂ (uM M) 0) →
            AnalyticAt ℂ u 0 →
            ∀ (b : OrderedFinpartition m) (i : Fin b.length),
              Tendsto
                (fun M => fun S : I =>
                  (iteratedFDeriv ℂ (b.partSize i) (uM M) 0 (v ∘ b.emb i)) S.1)
                atTop
                (𝓝 (fun S : I =>
                  (iteratedFDeriv ℂ (b.partSize i) u 0 (v ∘ b.emb i)) S.1)) := by
  have hPrefix := @packet9_finiteWindow_fixedPeriodUVCoordinatePrefix_tendsto_of_ball D σ hBall
  intro L hL hT m r J hJ g hg
  dsimp
  intro hFinite hUV b i
  classical
  let k := b.partSize i
  let e : Fin k → Fin m := b.emb i
  have he : Function.Injective e := (b.emb_strictMono i).injective
  let A := orderedBlockAmplitudeMap e he
  let J' : Fin k → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := J ∘ e
  have hJ' : Packet9FourierSupportedIn r J' := by
    intro q ω p hp
    exact hJ (e q) ω p hp
  let F := packet9BareProfileFourier J (packet9InitialDensity D g)
  let F' := packet9BareProfileFourier J' (packet9InitialDensity D g)
  have hF' : F' = F ∘ e := by
    funext q
    rfl
  let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
  let uM (M : ℕ) : (Fin m → ℂ) → UVCoords (packet7InitialRadius D) L := fun t =>
    fun S => (basis _).coord S (logNormalized (W (w M) g F 0 t))
  let u : (Fin m → ℂ) → UVCoords (packet7InitialRadius D) L := fun t => fun S =>
    (basis _).coord S (gmt20SignedUVPotential (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian (g : ℂ) F L t)
  let uM' (M : ℕ) : (Fin k → ℂ) → UVCoords (packet7InitialRadius D) L := fun t => fun S =>
    (basis _).coord S (logNormalized (W (w M) g F' 0 t))
  let u' : (Fin k → ℂ) → UVCoords (packet7InitialRadius D) L := fun t => fun S =>
    (basis _).coord S (gmt20SignedUVPotential (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian (g : ℂ) F' L t)
  let v : Fin m → (Fin m → ℂ) := fun q => Pi.single q (1 : ℂ)
  have hWeight (M : ℕ) (t : Fin k → ℂ) :
      W (w M) g F' 0 t = W (w M) g F 0 (A t) := by
    change gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian (g : ℂ) F' L (M : ℤ) t = _
    have h := signedUVWeight_orderedBlock (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian (g : ℂ) L (M : ℤ) F e he t
    rw [hF']
    exact h.symm
  have hCoord := hPrefix (L := L) hL hT (m := k) (r := r) (J := J') hJ' g hg
  apply tendsto_pi_nhds.mpr
  intro S
  have hCoordS := ((continuous_apply S).tendsto _).comp hCoord
  have hSubSequence : Tendsto
      (fun M => gmt20MixedDerivative (fun t : Fin k → ℂ => uM M (A t) S.1)) atTop
      (𝓝 (gmt20MixedDerivative (fun t : Fin k → ℂ => u (A t) S.1))) := by
    have hInputEq (M : ℕ) :
        gmt20MixedDerivative (fun t : Fin k → ℂ => uM' M t S.1) =
          gmt20MixedDerivative (fun t : Fin k → ℂ => uM M (A t) S.1) := by
      apply congrArg gmt20MixedDerivative
      funext t
      exact congrArg (fun z => (basis _).coord S.1 (logNormalized z)) (hWeight M t)
    have hLimitEq :
        gmt20MixedDerivative (fun t : Fin k → ℂ => u' t S.1) =
          gmt20MixedDerivative (fun t : Fin k → ℂ => u (A t) S.1) := by
      apply congrArg gmt20MixedDerivative
      funext t
      exact congrArg (fun z => (basis _).coord S.1 z)
        (signedUVPotential_orderedBlock (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian (g : ℂ) L F e he t)
    have h := hCoordS.congr' (Filter.Eventually.of_forall hInputEq)
    rw [hLimitEq] at h
    simpa [uM', uM, u', u, F', F, w] using h
  have hDerivativeM : ∀ᶠ M : ℕ in atTop,
      gmt20MixedDerivative (fun t : Fin k → ℂ => uM M (A t) S.1) =
        (iteratedFDeriv ℂ k (uM M) 0 (v ∘ e)) S.1 := by
    have hv : (v ∘ e) = (fun q => Pi.single (e q) (1 : ℂ)) := by
      funext q
      rfl
    rw [hv]
    let evalS : UVCoords (packet7InitialRadius D) L →L[ℂ] ℂ := ContinuousLinearMap.proj S.1
    filter_upwards [hFinite] with M hM
    have h := mixedDerivative_coord_comp_orderedBlock (uM M) hM evalS A e
      (orderedBlockAmplitudeMap_zero e he) (orderedBlockAmplitudeMap_single e he)
    simpa [gmt20MixedDerivative, Function.comp_apply, evalS, v] using h
  have hDerivativeLimit :
      gmt20MixedDerivative (fun t : Fin k → ℂ => u (A t) S.1) =
        (iteratedFDeriv ℂ k u 0 (v ∘ e)) S.1 := by
    have hv : (v ∘ e) = (fun q => Pi.single (e q) (1 : ℂ)) := by
      funext q
      rfl
    rw [hv]
    let evalS : UVCoords (packet7InitialRadius D) L →L[ℂ] ℂ := ContinuousLinearMap.proj S.1
    have h := mixedDerivative_coord_comp_orderedBlock u hUV evalS A e
      (orderedBlockAmplitudeMap_zero e he) (orderedBlockAmplitudeMap_single e he)
    simpa [gmt20MixedDerivative, Function.comp_apply, evalS, v] using h
  have hFinal := hSubSequence.congr' (hDerivativeM.mono fun M hM => hM)
  rw [hDerivativeLimit] at hFinal
  simpa [uM, u, v, e, k, w, F] using hFinal

/-- Fixed-period convergence of every UV coordinate jet used by the ordered-partition readout,
including the empty coordinate. The empty coordinate is locally constant once the vacuum factor
is nonzero; the supported-profile common-ball estimate supplies that nonvanishing eventually in
the torus cutoff. The period L remains fixed throughout this limit (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem packet9_finiteWindow_fixedPeriodUVJets_tendsto_of_analyticity
    (D : AdaptedInfraredCutoffData) {σ : ℝ≥0}
    (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w p σ) :
    ∀ {L : ℝ} (hL : 0 < L), 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)},
        Packet9FourierSupportedIn r J →
          ∀ g : ℝ, ‖(g : ℂ)‖₊ < σ →
            let c := packet7InitialRadius D
            let P := packet7C3Parameters D
            let F := packet9BareProfileFourier J (packet9InitialDensity D g)
            let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
            let uM (M : ℕ) : (Fin m → ℂ) → UVCoords c L := fun t => fun S =>
              (basis _).coord S (logNormalized (W (w M) g F 0 t))
            let u : (Fin m → ℂ) → UVCoords c L := fun t => fun S =>
              (basis _).coord S (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian
                (g : ℂ) F L t)
            let v (i : Fin m) := Pi.single i (1 : ℂ)
            (∀ᶠ M : ℕ in atTop, AnalyticAt ℂ (uM M) 0) →
            AnalyticAt ℂ u 0 →
            ∀ (b : OrderedFinpartition m) (i : Fin b.length),
              Tendsto
                (fun M => iteratedFDeriv ℂ (b.partSize i) (uM M) 0 (v ∘ b.emb i))
                atTop
                (𝓝 (iteratedFDeriv ℂ (b.partSize i) u 0 (v ∘ b.emb i))) := by
  have hSubjets :=
    @packet9_finiteWindow_fixedPeriodUVSubjets_tendsto_of_analyticity D σ hBall
  intro L hL hT m r J hJ g hg
  dsimp
  intro hFinite hUV b i
  classical
  have hBlocks := hSubjets (L := L) hL hT (m := m) (r := r) (J := J) hJ
    g hg hFinite hUV b i
  obtain ⟨U, hU0, hUopen, hNZ⟩ :=
    (packet9UV_supportedBallFacts D hL hJ (hBall hL hT) (packet9InitialDensity D g)
      (g : ℂ) hg).1
  have hNZNat : ∀ᶠ M : ℕ in atTop, ∀ t ∈ U,
      scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (g : ℂ)
        (packet9BareProfileFourier J (packet9InitialDensity D g)) L (M : ℤ) t) ≠ 0 :=
    (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hNZ
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let d := packet9InitialDensity D g
  let F := packet9BareProfileFourier J d
  let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
  let uM (M : ℕ) : (Fin m → ℂ) → UVCoords c L := fun t => fun S =>
    (basis _).coord S (logNormalized (W (w M) g F 0 t))
  let u : (Fin m → ℂ) → UVCoords c L := fun t => fun S =>
    (basis _).coord S (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian
      (g : ℂ) F L t)
  let v (j : Fin m) : Fin m → ℂ := Pi.single j (1 : ℂ)
  let k := b.partSize i
  let e : Fin k → Fin m := b.emb i
  have he : Function.Injective e := (b.emb_strictMono i).injective
  let A := orderedBlockAmplitudeMap e he
  have hA0 : A 0 = 0 := orderedBlockAmplitudeMap_zero e he
  have hAsingle (q : Fin k) : A (Pi.single q (1 : ℂ)) = Pi.single (e q) 1 :=
    orderedBlockAmplitudeMap_single e he q
  let V : Set (Fin k → ℂ) := A ⁻¹' U
  have hV0 : 0 ∈ V := by
    change A 0 ∈ U
    rw [hA0]
    exact hU0
  have hVopen : IsOpen V := hUopen.preimage A.continuous
  have hVnhds : V ∈ 𝓝 (0 : Fin k → ℂ) := hVopen.mem_nhds hV0
  let evalEmpty : UVCoords c L →L[ℂ] ℂ := ContinuousLinearMap.proj ∅
  let qM (M : ℕ) : (Fin k → ℂ) → ℂ := fun s => evalEmpty (uM M (A s))
  let q : (Fin k → ℂ) → ℂ := fun s => evalEmpty (u (A s))
  have hDerMzero : ∀ᶠ M : ℕ in atTop,
      (iteratedFDeriv ℂ k (uM M) 0 (v ∘ b.emb i)) ∅ = 0 := by
    filter_upwards [hFinite, hNZNat] with M hM hVacM
    have hComp : AnalyticAt ℂ (fun s : Fin k → ℂ => uM M (A s)) 0 :=
      hM.comp_of_eq (A.analyticAt 0) hA0
    have hqAnalytic : AnalyticAt ℂ (qM M) 0 := by
      change AnalyticAt ℂ (fun s => evalEmpty (uM M (A s))) 0
      exact (evalEmpty.analyticAt (uM M (A 0))).comp_of_eq hComp rfl
    have hLocal : qM M =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hVnhds] with s hs
      have hNZs := hVacM (A s) hs
      change scalarPart (logNormalized (W (w M) g F 0 (A s))) = 0
      simpa only [W, scalarPart] using scalarPart_logNormalized hNZs
    have hNZ0 := hVacM 0 hU0
    have hzero : qM M 0 = 0 := by
      change scalarPart (logNormalized (W (w M) g F 0 (A 0))) = 0
      rw [hA0]
      simpa only [W, scalarPart] using scalarPart_logNormalized hNZ0
    have hScalar := gmt20MixedDerivative_eq_zero_of_local_const
      (b.partSize_pos i) (qM M) hqAnalytic 0 hLocal hzero
    have hChain := mixedDerivative_coord_comp_orderedBlock (uM M) hM evalEmpty A e hA0 hAsingle
    change gmt20MixedDerivative (qM M) =
      evalEmpty (iteratedFDeriv ℂ k (uM M) 0 (fun q => Pi.single (e q) 1)) at hChain
    have hDir : (v ∘ b.emb i) = (fun q => Pi.single (e q) 1) := by
      funext q
      rfl
    rw [← hDir] at hChain
    simpa [evalEmpty] using (hScalar.symm.trans hChain).symm
  have hLimitLocal : q =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hVnhds] with s hs
    have hNZs : ∀ᶠ N : ℤ in atTop,
        scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
          (g : ℂ) F L N (A s)) ≠ 0 := by
      filter_upwards [hNZ] with N hN
      exact hN (A s) hs
    change (basis _).coord ∅
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) F L (A s)) = 0
    rw [signedUVPotential_coord_eq_lim P packet7C3UVProfile c packet7Gaussian
      (g : ℂ) L F (A s) ∅]
    have hSeq : ∀ᶠ N : ℤ in atTop,
        0 = (basis _).repr
          (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
            (g : ℂ) F L N (A s))) ∅ := by
      filter_upwards [hNZs] with N hN
      have hrepr : (basis (irDim c L)).repr
          (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
            (g : ℂ) F L N (A s))) ∅ =
          scalarPart (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
            (g : ℂ) F L N (A s))) := by rfl
      rw [hrepr]
      exact (scalarPart_logNormalized hN).symm
    have hTendsto : Tendsto (fun N : ℤ =>
        (basis (irDim c L)).repr
          (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
            (g : ℂ) F L N (A s))) ∅) atTop (𝓝 0) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℤ => (0 : ℂ)) atTop (𝓝 0)).congr' hSeq
    exact hTendsto.limUnder_eq
  have hLimitComp : AnalyticAt ℂ (fun s : Fin k → ℂ => u (A s)) 0 :=
    hUV.comp_of_eq (A.analyticAt 0) hA0
  have hqLimitAnalytic : AnalyticAt ℂ q 0 := by
    change AnalyticAt ℂ (fun s => evalEmpty (u (A s))) 0
    exact (evalEmpty.analyticAt (u (A 0))).comp_of_eq hLimitComp rfl
  have hNZ0 : ∀ᶠ N : ℤ in atTop,
      scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
        (g : ℂ) F L N 0) ≠ 0 := by
    filter_upwards [hNZ] with N hN
    exact hN 0 hU0
  have hLimitZero : q 0 = 0 := by
    change (basis _).coord ∅
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) F L (A 0)) = 0
    rw [hA0, signedUVPotential_coord_eq_lim P packet7C3UVProfile c packet7Gaussian
      (g : ℂ) L F 0 ∅]
    have hSeq : ∀ᶠ N : ℤ in atTop,
        0 = (basis _).repr
          (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
            (g : ℂ) F L N 0)) ∅ := by
      filter_upwards [hNZ0] with N hN
      have hrepr : (basis (irDim c L)).repr
          (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
            (g : ℂ) F L N 0)) ∅ =
          scalarPart (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
            (g : ℂ) F L N 0)) := by rfl
      rw [hrepr]
      exact (scalarPart_logNormalized hN).symm
    have hTendsto : Tendsto (fun N : ℤ =>
        (basis (irDim c L)).repr
          (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
            (g : ℂ) F L N 0)) ∅) atTop (𝓝 0) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℤ => (0 : ℂ)) atTop (𝓝 0)).congr' hSeq
    exact hTendsto.limUnder_eq
  have hScalarLimit := gmt20MixedDerivative_eq_zero_of_local_const
    (b.partSize_pos i) q hqLimitAnalytic 0 hLimitLocal hLimitZero
  have hChainLimit := mixedDerivative_coord_comp_orderedBlock u hUV evalEmpty A e hA0 hAsingle
  change gmt20MixedDerivative q =
    evalEmpty (iteratedFDeriv ℂ k u 0 (fun q => Pi.single (e q) 1)) at hChainLimit
  have hDir : (v ∘ b.emb i) = (fun q => Pi.single (e q) 1) := by
    funext q
    rfl
  rw [← hDir] at hChainLimit
  have hDerLimit : (iteratedFDeriv ℂ k u 0 (v ∘ b.emb i)) ∅ = 0 := by
    simpa [evalEmpty] using (hScalarLimit.symm.trans hChainLimit).symm
  have hEmptyCoord : Tendsto
      (fun M => (iteratedFDeriv ℂ k (uM M) 0 (v ∘ b.emb i)) ∅) atTop
      (𝓝 ((iteratedFDeriv ℂ k u 0 (v ∘ b.emb i)) ∅)) := by
    have hEq : (fun _ : ℕ => (0 : ℂ)) =ᶠ[atTop]
        (fun M => (iteratedFDeriv ℂ k (uM M) 0 (v ∘ b.emb i)) ∅) :=
      hDerMzero.mono fun M hM => hM.symm
    have hConst : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop
        (𝓝 ((iteratedFDeriv ℂ k u 0 (v ∘ b.emb i)) ∅)) := by
      simpa [hDerLimit] using (tendsto_const_nhds : Tendsto
        (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    exact Tendsto.congr' hEq hConst
  have hCoord : ∀ S : Finset (Fin (4 * irDim c L)),
      Tendsto (fun M => (iteratedFDeriv ℂ k (uM M) 0 (v ∘ b.emb i)) S) atTop
        (𝓝 ((iteratedFDeriv ℂ k u 0 (v ∘ b.emb i)) S)) := by
    intro S
    by_cases hS : S.Nonempty
    · let I := {S : Finset (Fin (4 * irDim c L)) // S.Nonempty}
      let sI : I := ⟨S, hS⟩
      have hEval := ((continuous_apply sI).tendsto _).comp hBlocks
      have hEval' := hEval
      change Tendsto
        (fun M => (fun S' : I => (iteratedFDeriv ℂ k (uM M) 0 (v ∘ b.emb i)) S'.1) sI)
        atTop
        (𝓝 ((fun S' : I => (iteratedFDeriv ℂ k u 0 (v ∘ b.emb i)) S'.1) sI)) at hEval'
      have hInput : (fun M =>
          (iteratedFDeriv ℂ k (uM M) 0 (v ∘ b.emb i)) S) =
          (fun M => (fun S' : I =>
            (iteratedFDeriv ℂ k (uM M) 0 (v ∘ b.emb i)) S'.1) sI) := by
        funext M
        rfl
      rw [hInput]
      exact hEval'
    · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      exact hEmptyCoord
  exact tendsto_pi_nhds.mpr hCoord

private theorem packet9FixedPrefixCoordsConst
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (a : Alg n) (z : X) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun _ : X => a) z := by
  intro S
  exact analyticAt_const

private theorem packet9FixedPrefixCoordsAdd
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f g : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (hg : Packet9FiniteWindowAlgCoordsAnalytic g z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x + g x) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S (f x + g x)) z
  simp only [map_add]
  exact (hf S).add (hg S)

private theorem packet9FixedPrefixCoordsSmul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {a : X → ℂ} {f : X → Alg n} {z : X}
    (ha : AnalyticAt ℂ a z) (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => a x • f x) z := by
  intro S
  change AnalyticAt ℂ (fun x => (basis n).coord S (a x • f x)) z
  simp only [map_smul, smul_eq_mul]
  exact ha.mul (hf S)

private theorem packet9FixedPrefixCoordMulApply {n : ℕ}
    (U : Finset (Fin (4 * n))) (x y : Alg n) :
    (basis n).coord U (x * y) =
      ∑ S : Finset (Fin (4 * n)), ∑ T : Finset (Fin (4 * n)),
        (basis n).coord S x * (basis n).coord T y *
          (basis n).coord U (basis n S * basis n T) := by
  classical
  conv_lhs => rw [← (basis n).sum_repr x, ← (basis n).sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  simp_rw [← Module.Basis.coord_apply]
  rw [Finset.sum_comm]

private theorem packet9FixedPrefixCoordsMul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f g : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (hg : Packet9FiniteWindowAlgCoordsAnalytic g z) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x * g x) z := by
  intro U
  have heq : (fun x => (basis n).coord U (f x * g x)) =
      ∑ S : Finset (Fin (4 * n)), ∑ T : Finset (Fin (4 * n)),
        fun x => (basis n).coord S (f x) * (basis n).coord T (g x) *
          (basis n).coord U (basis n S * basis n T) := by
    funext x
    simpa only [Finset.sum_apply] using packet9FixedPrefixCoordMulApply U (f x) (g x)
  rw [heq]
  apply Finset.univ.analyticAt_sum
  intro S hS
  apply Finset.univ.analyticAt_sum
  intro T hT
  exact ((hf S).mul (hg T)).mul analyticAt_const

private theorem packet9FixedPrefixCoordsPow
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z) (k : ℕ) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => f x ^ k) z := by
  induction k with
  | zero =>
      simpa only [pow_zero] using packet9FixedPrefixCoordsConst (1 : Alg n) z
  | succ k ih =>
      simpa only [pow_succ] using packet9FixedPrefixCoordsMul ih hf

private theorem packet9FixedPrefixCoordsLogNormalized
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f : X → Alg n} {z : X}
    (hf : Packet9FiniteWindowAlgCoordsAnalytic f z)
    (h0 : scalarPart (f z) ≠ 0) :
    Packet9FiniteWindowAlgCoordsAnalytic (fun x => logNormalized (f x)) z := by
  have hscalar : AnalyticAt ℂ (fun x => scalarPart (f x)) z := by
    change AnalyticAt ℂ (fun x => (basis n).coord ∅ (f x)) z
    exact hf ∅
  have hinv : AnalyticAt ℂ (fun x => (scalarPart (f x))⁻¹) z := hscalar.inv h0
  have hscaled := packet9FixedPrefixCoordsSmul hinv hf
  have hbase := packet9FixedPrefixCoordsAdd hscaled
    (packet9FixedPrefixCoordsConst (-1) z)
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
    exact analyticAt_const.mul (packet9FixedPrefixCoordsPow hbase (k + 1) S)
  convert hsum using 1
  ext x
  simp

/-- The fixed-period UV-coordinate jet convergence along every ordered block, with its analytic
hypotheses supplied by the finite Grassmann weight and the physical ball. Only the UV cutoff tends
to infinity here; the torus period remains a parameter for the later outer limit.

Quantifier order: the coupling radius `σ` and the ball hypothesis `hBall` are fixed first,
for the adapted cutoff data `D`; then `∀ L m r J` (the support radius `r` and the profiles `J` of
any number `m` of slots), then `∀ g` with `‖g‖₊ < σ`, then `∀ b i`. No radius depends on `L`, `m`,
`r` or `J`. -/
theorem packet9_finiteWindow_fixedPeriodUVJets_tendsto_of_fourierSupported
    (D : AdaptedInfraredCutoffData) {σ : ℝ≥0}
    (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w p σ) :
    ∀ {L : ℝ} (hL : 0 < L), 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)},
        Packet9FourierSupportedIn r J →
        ∀ g : ℝ, ‖(g : ℂ)‖₊ < σ →
          ∀ (b : OrderedFinpartition m) (i : Fin b.length),
            let c := packet7InitialRadius D
            let P := packet7C3Parameters D
            let F := packet9BareProfileFourier J (packet9InitialDensity D g)
            let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
            let uM (M : ℕ) : (Fin m → ℂ) → UVCoords c L := fun t => fun S =>
              (basis _).coord S (logNormalized (W (w M) g F 0 t))
            let u : (Fin m → ℂ) → UVCoords c L := fun t => fun S =>
              (basis _).coord S (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian
                (g : ℂ) F L t)
            let v (j : Fin m) := Pi.single j (1 : ℂ)
            Tendsto
              (fun M => iteratedFDeriv ℂ (b.partSize i) (uM M) 0 (v ∘ b.emb i))
              atTop
              (𝓝 (iteratedFDeriv ℂ (b.partSize i) u 0 (v ∘ b.emb i))) := by
  intro L hL hT m r J hJ g hg b i
  have hJet := packet9_finiteWindow_fixedPeriodUVJets_tendsto_of_analyticity D hBall
    (L := L) hL hT (m := m) (r := r) (J := J) hJ g hg
  have hFacts := packet9UV_supportedBallFacts D hL hJ (hBall hL hT)
    (packet9InitialDensity D g) (g : ℂ) hg
  obtain ⟨⟨U, hU0, hUopen, hNZ⟩, hPotential, -⟩ := hFacts
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let d := packet9InitialDensity D g
  let F := packet9BareProfileFourier J d
  let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
  let uM (M : ℕ) : (Fin m → ℂ) → UVCoords c L := fun t => fun S =>
    (basis _).coord S (logNormalized (W (w M) g F 0 t))
  let u : (Fin m → ℂ) → UVCoords c L := fun t => fun S =>
    (basis _).coord S (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian
      (g : ℂ) F L t)
  have hNatNZ : ∀ᶠ M : ℕ in atTop, ∀ t ∈ U,
      scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
        (g : ℂ) F L (M : ℤ) t) ≠ 0 :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun M : ℕ => (M : ℤ)) atTop atTop).eventually hNZ
  have hFinite : ∀ᶠ M : ℕ in atTop, AnalyticAt ℂ (uM M) 0 := by
    filter_upwards [hNatNZ] with M hNZM
    have hWeight := gmt20SignedUVWeight_algCoordsAnalytic P packet7C3UVProfile c
      packet7Gaussian (g : ℂ) F L (M : ℤ)
    have hLog := packet9FixedPrefixCoordsLogNormalized hWeight (hNZM 0 hU0)
    apply analyticAt_pi_iff.mpr
    intro S
    simpa [uM, W, w, c, P, d, F] using hLog S
  have hUV : AnalyticAt ℂ u 0 := by
    apply analyticAt_pi_iff.mpr
    intro S
    simpa [u, c, P, F, d] using hPotential S
  exact hJet hFinite hUV b i

/-- Step (i) with the radius of the uniform physical ball: there is one coupling radius `R > 0`,
depending only on `D, ε`, such that for every admissible period `L`, every `m`, `r` and profile
family `J` supported in the momentum disc of radius `r`, every `g` with `‖g‖₊ < R`, and every
ordered block, the finite-window UV jets of the initial term converge as the cutoff `M → ∞` to the
jets of the signed UV potential at the same `L`.
Quantifier order: `∀ D ε`, `∃ R`, then `∀ L m r J`, then `∀ g`, then `∀ b i`. -/
theorem packet9_finiteWindow_fixedPeriodUVJets_tendsto_uniformInPeriod
    (D : AdaptedInfraredCutoffData) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ R : ℝ≥0, 0 < R ∧
      ∀ {L : ℝ} (hL : 0 < L), 1 ≤ (packet7InitialRadius D / 2) * L →
        ∀ {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)},
          Packet9FourierSupportedIn r J →
          ∀ g : ℝ, ‖(g : ℂ)‖₊ < R →
            ∀ (b : OrderedFinpartition m) (i : Fin b.length),
              let c := packet7InitialRadius D
              let P := packet7C3Parameters D
              let F := packet9BareProfileFourier J (packet9InitialDensity D g)
              let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
              let uM (M : ℕ) : (Fin m → ℂ) → UVCoords c L := fun t => fun S =>
                (basis _).coord S (logNormalized (W (w M) g F 0 t))
              let u : (Fin m → ℂ) → UVCoords c L := fun t => fun S =>
                (basis _).coord S (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian
                  (g : ℂ) F L t)
              let v (j : Fin m) := Pi.single j (1 : ℂ)
              Tendsto
                (fun M => iteratedFDeriv ℂ (b.partSize i) (uM M) 0 (v ∘ b.emb i))
                atTop
                (𝓝 (iteratedFDeriv ℂ (b.partSize i) u 0 (v ∘ b.emb i))) := by
  obtain ⟨R, hR, H⟩ := packet9UV_physicalRescaledBall_uniformInPeriod D ε hε hsmall
  exact ⟨R, hR, fun {L} hL hT {m} {r} {J} hJ g hg b i =>
    packet9_finiteWindow_fixedPeriodUVJets_tendsto_of_fourierSupported D
      (fun {L} hL hT {n} w p => H hL hT w p) hL hT hJ g hg b i⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

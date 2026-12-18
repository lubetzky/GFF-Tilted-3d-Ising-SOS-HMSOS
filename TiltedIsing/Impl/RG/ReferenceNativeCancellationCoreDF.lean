-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTelescopeAssembly
public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
public import TiltedIsing.Impl.RG.UVSupportedProfilePeriod
import all TiltedIsing.Impl.RG.TracedFourSourceFromUniformUV
import TiltedIsing.Impl.RG.UVFiniteProfileReadout
import Mathlib.Tactic

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped Topology FourierTransform SchwartzMap NNReal ENNReal

namespace TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- A sufficient internal core at the selected coupling, with the joint UV radius
fixed before the order, and fixed-period cancellation on the transported lists. -/
def Packet9ReferenceNativeCancellationCoreDF
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∃ σ : ℝ≥0, ‖(u : ℂ)‖₊ < σ ∧
    (∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w p σ) ∧
    ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∃ k₁ : ℕ+,
      ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ k : ℕ+, k₁ ≤ k →
        let J := fun i ω => packet9TransportedSourceR c (a i) k ω
        Packet9InfraredSumDFAt D u J ∧
        (∀ j : ℕ, ∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (packet9ShellScalarFun D u J j L) 0) ∧
        ∀ᶠ L : ℝ in atTop, Tendsto (packet9FiniteCumulant D u J L) atTop (𝓝 0)

/-- The reflected transport belongs to any open momentum disc strictly beyond R/k. -/
theorem packet9TransportedSourceR_supported_of_lt
    {m : ℕ} {ε R r : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin m → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (c : Fin 3 → Bool → ℂ)
    (k : ℕ+) (hk : R < ((k : ℕ) : ℝ) * r) :
    Packet9FourierSupportedIn r (fun i ω => packet9TransportedSourceR c (a i) k ω) := by
  intro i ω p hp
  rw [packet9TransportedSourceR_fourier_eq, Function.comp_apply]
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have hb := (packet9_transportedSource_fourier_tsupport_subset c (a i) k ω
    (fun s => ha.2.2.2.1 i k s) h).2
  have he : ‖(WithLp.toLp 2 ![p.1, p.2] : ReferenceSamplingPlane)‖ = planeNorm p := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [planeNorm, Real.norm_eq_abs, sq_abs]
  rw [packet8ModeMomentum.norm_map, norm_smul, Real.norm_of_nonneg (by positivity), he,
    ← mul_assoc, mul_right_comm (2 * Real.pi), mul_inv_cancel₀ (by positivity), one_mul] at hb
  exact hk.not_ge ((mul_le_mul_of_nonneg_left hp (by positivity)).trans hb)

/-- The order-zero slice of the same series gives convergence on the source germ. -/
private theorem packet9SupportedUV_of_ball
    (D : AdaptedInfraredCutoffData) {u L r : ℝ} {m : ℕ}
    {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hJ : Packet9FourierSupportedIn r J) (hL : 0 < L)
    {R : ℝ≥0} (hg : ‖(u : ℂ)‖₊ < R)
    (H : ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
      Packet9UVPhysicalRescaledBallAt D L w p R) :
    AnalyticAt ℂ (packet9UVScalarFun D u J L) 0 ∧
    Tendsto (packet9UVScalarDFAt D u J L) atTop (𝓝 (packet9UVScalarAt D u J L)) ∧
    ∀ᶠ t in 𝓝 (0 : Fin m → ℂ),
      Tendsto (fun N => packet9UVScalarFunN D u J L N t) atTop
        (𝓝 (packet9UVScalarFun D u J L t)) ∧
      ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius D) L)), ∃ v : ℂ,
        Tendsto (fun N : ℤ => (basis _).repr (logNormalized (gmt20SignedUVWeight
          (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian
          (u : ℂ) (packet9BareProfileFourier J (packet9InitialDensity D u)) L N t)) S)
          atTop (𝓝 v) := by
  classical
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let g := (u : ℂ)
  let d := packet9InitialDensity D u
  let F := packet9BareProfileFourier J d
  let f := packet9UVScalarFun D u J L
  obtain ⟨B, hB⟩ := packet9UV_exists_finiteTransfers_of_fourierSupported D hL hJ
  let k := Fintype.card (↥B × ℤˣ)
  let e := Fintype.equivFin (↥B × ℤˣ)
  let n (a : Fin k) := (e.symm a).1.val
  let w (a : Fin k) := (e.symm a).2
  let J₀ a := packet8UVPlaneWave L (w a) (packet8UVTransfer D L (n a))
  let E := ℂ × (Fin k → ℂ)
  obtain ⟨δ, hδ, M, hVac, hBall⟩ := H w n
  let T₀ : (Fin m → ℂ) →L[ℂ] (Fin k → ℂ) :=
    ContinuousLinearMap.pi fun a =>
      ∑ i, (F i (w a) (packet8UVTransfer D L (n a)) / (L : ℂ)^2) • ContinuousLinearMap.proj i
  let T : (Fin m → ℂ) →L[ℂ] E :=
    (0 : (Fin m → ℂ) →L[ℂ] ℂ).prod ((δ : ℂ)⁻¹ • T₀)
  let x : E := (g, 0)
  let A (t : Fin m → ℂ) := x + T t
  have hx : ‖x‖₊ < R := by
    change ‖(g, (0 : Fin k → ℂ))‖₊ < R
    rwa [Prod.nnnorm_def, nnnorm_zero, max_eq_left zero_le]
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hA : AnalyticAt ℂ A 0 := analyticAt_const.add (T.analyticAt 0)
  have hA0 : A 0 = x := by simp [A]
  have hA₁ (t : Fin m → ℂ) : (A t).1 = g := by
    change g + 0 = g
    exact add_zero g
  have hAx : ‖A 0‖₊ < R := by rw [hA0]; exact hx
  have hAg : A 0 ∈ Metric.eball 0 (R : ℝ≥0∞) := by
    apply mem_eball_zero_iff.mpr
    simpa only [enorm_eq_nnnorm, ENNReal.coe_lt_coe] using hAx
  let W N (t : Fin m → ℂ) := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g F L N t
  let W₀ N (z : E) := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian z.1 J₀ L N
    ((δ : ℂ) • z.2)
  have hW (N : ℤ) (t : Fin m → ℂ) : W N t = W₀ N (A t) := by
    have h := packet9UV_sourceTerm_eq_finiteTransferAmplitudes D hL F B (hB d) N t
    let a₀ (a : Fin k) := ∑ i, t i * (F i (w a) (packet8UVTransfer D L (n a)) / (L : ℂ)^2)
    change gmt20SignedUVSourceTerm _ _ _ _ F t = gmt20SignedUVSourceTerm _ _ _ _ J₀ a₀ at h
    have hTt : a₀ = T₀ t := by funext a; simp [a₀, T₀, mul_comm]
    have hA₂ : (δ : ℂ) • (A t).2 = T₀ t := by
      change (δ : ℂ) • ((0 : Fin k → ℂ) + (δ : ℂ)⁻¹ • T₀ t) = T₀ t
      rw [zero_add, smul_smul, mul_inv_cancel₀ hδ', one_smul]
    dsimp only [W, W₀]
    rw [hA₁, hA₂]
    unfold gmt20SignedUVWeight
    rw [h, hTt]
  let raw (N : ℤ) (z : E) := Complex.log (scalarPart (W₀ N z) / scalarPart (W₀ N (z.1, 0)))
  have hFin (N : ℤ) : packet8UVScalarN D g F L N = raw N ∘ A := by
    funext t
    rw [packet8UVScalarN, Function.comp_apply]
    dsimp only [raw]
    rw [hA₁]
    change Complex.log (scalarPart (W N t) / scalarPart (W N 0)) =
      Complex.log (scalarPart (W₀ N (A t)) / scalarPart (W₀ N x))
    rw [hW, hW, hA0]
  have hLimit : f = (fun z : E => limUnder (atTop : Filter ℤ) (fun N => raw N z)) ∘ A := by
    funext t
    change gmt20SignedUVScalar P packet7C3UVProfile c packet7Gaussian g F L t = _
    rw [packet8UVScalarN_limUnder D g F L t]
    simp only [hFin, Function.comp_apply]
  obtain ⟨hSum, pN, p, hb, hp, hN, hP⟩ := hBall ∅
  have hN' : ∀ᶠ N : ℤ in atTop, HasFPowerSeriesOnBall (raw N) (pN N) 0 R := by
    simpa only [raw, W₀, ite_eq_left rfl, ite_true] using hN
  have hP' : HasFPowerSeriesOnBall (fun z => limUnder atTop fun N => raw N z) p 0 R := by
    simpa only [raw, W₀, ite_eq_left rfl, ite_true] using hP
  refine ⟨?_, ?_, ?_⟩
  · change AnalyticAt ℂ f 0
    rw [hLimit]
    exact (hP'.analyticAt_of_mem hAg).comp hA
  · change Tendsto (fun N => gmt20MixedDerivative (packet8UVScalarN D g F L N)) atTop
      (𝓝 (gmt20MixedDerivative f))
    rw [hLimit]
    simp only [hFin]
    exact packet9UV_mixedDerivative_slice_tendsto_of_jointSeries
      (fN := raw) (f := fun z => limUnder atTop fun N => raw N z) hx T (M ∅)
      hSum hb hp hN' hP'
  filter_upwards [hA.continuousAt.eventually_mem (Metric.isOpen_eball.mem_nhds hAg)] with t ht
  have ht' : ‖A t‖₊ < R := by
    simpa only [enorm_eq_nnnorm, ENNReal.coe_lt_coe] using mem_eball_zero_iff.mp ht
  have hVal (S : Finset (Fin (4 * irDim c L))) :
      let v (N : ℤ) (z : E) := if S = ∅ then raw N z else
        (basis _).coord S (logNormalized (W₀ N z))
      Tendsto (fun N => v N (A t)) atTop (𝓝 (limUnder atTop fun N => v N (A t))) := by
    intro v
    obtain ⟨hs, qN, q, hq, hlim, hqN, hq'⟩ := hBall S
    have hv := packet9UV_mixedDerivative_slice_tendsto_of_jointSeries
      (fN := v) (f := fun z => limUnder atTop fun N => v N z)
      (m := 0) ht' 0 (M S) hs hq hlim hqN hq'
    simpa only [gmt20MixedDerivative, iteratedFDeriv_zero_apply, zero_apply, add_zero] using hv
  constructor
  · change Tendsto (fun N => packet8UVScalarN D g F L N t) atTop (𝓝 (f t))
    simp only [hFin, hLimit, Function.comp_apply]
    simpa only [ite_true] using hVal ∅
  · intro S
    change ∃ v, Tendsto (fun N => (basis _).repr (logNormalized (W N t)) S) atTop (𝓝 v)
    simp only [hW]
    by_cases he : S = ∅
    · subst S
      exact ⟨0, tendsto_const_nhds.congr' (hVac.mono fun N hN =>
        (scalarPart_logNormalized (hN (A t) ht)).symm)⟩
    · have hv := hVal S
      simp only [ite_eq_right he, Module.Basis.coord_apply] at hv
      exact ⟨_, hv⟩

/-- Pass the fixed-period derivative interchange through the plane limit. -/
theorem packet9ReferenceNativeCancellationCore_of_df
    {D : AdaptedInfraredCutoffData} {u : ℝ} {c : Fin 3 → Bool → ℂ}
    (h : Packet9ReferenceNativeCancellationCoreDF D u c) :
    Packet9ReferenceNativeCancellationCore D u c := by
  obtain ⟨σ, hu, H, h⟩ := h
  intro m hm ε R S
  obtain ⟨k₁, h₁⟩ := h m hm ε R S
  refine ⟨k₁, ?_⟩
  intro a ha k hk
  let J := fun i ω => packet9TransportedSourceR c (a i) k ω
  have hJ : Packet9FourierSupportedIn (R / ((k : ℕ) : ℝ) + 1) J := by
    apply packet9TransportedSourceR_supported_of_lt ha
    have hp : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
    rw [mul_add, mul_div_cancel₀ _ hp.ne', mul_one]
    exact lt_add_of_pos_right _ hp
  obtain ⟨⟨_, hDF, hShell, hs, ht⟩, hA, hz⟩ := h₁ a ha k hk
  have Huv := (eventual_admissible_period D).mono fun _ hL =>
    packet9SupportedUV_of_ball D hJ hL.1 hu (H hL.1 hL.2)
  have he : packet9UVScalarDFLim D u J =ᶠ[atTop] packet9UVScalarAt D u J :=
    Huv.mono fun _ hL => hL.2.1.limUnder_eq
  have hp := hDF.2.congr' he
  have eq : packet9PlaneUVScalar D u J = packet9PlaneUVScalarDF D u J := hp.limUnder_eq
  refine ⟨Huv.mono fun _ hL => hL.2.2.mono fun _ ht => ht.2,
    Huv.mono fun _ hL => hL.2.2.mono fun _ ht => ht.1,
    ⟨Huv.mono fun _ hL => hL.1, hA⟩, ?_, hShell, ⟨hs, ?_⟩, ?_⟩
  · unfold Packet9PlaneUVLimit
    rw [eq]
    exact hp
  · rw [eq]
    exact ht
  · exact tendsto_const_nhds.congr' (hz.mono fun _ hL => hL.limUnder_eq.symm)

/-- Component (b) on a neighborhood of zero in the adapted carrier coupling. -/
theorem packet9ReferenceTestedTelescope_of_nativeCancellationCoreDF
    (P : GMT20WardTorusParameters) {w δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw : δ ≤ w)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (T : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (hT : ∀ i, (T i).det ≠ 0)
    (hshape : ∀ i, ∃ q : Matrix (Fin 2) (Fin 2) ℝ × ℝ,
      q.1 ∈ K ∧ 1 ≤ q.2 ∧ T i = Real.sqrt q.2 • q.1)
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (h : Packet9ReferenceNativeCancellationCoreDF D u c) :
    ∀ᶠ g : ℂ in 𝓝 0, Packet9ReferenceTestedTelescope D u P χ T hT c g := by
  obtain ⟨ρ, hρ, H⟩ := packet9ReferenceTestedTelescope_of_nativeCancellationCore
    P hP hδ hw χ K hK hvol T hT hshape D u c (packet9ReferenceNativeCancellationCore_of_df h)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with g hg
  exact H g hg

end TiltedIsing.Impl.RG.Weak51

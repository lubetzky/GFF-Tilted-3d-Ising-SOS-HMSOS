-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticConjugateShell
public import TiltedIsing.Impl.Reference.C3QuarticSelectedRestart
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.C3QuarticRestartVolume
import TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic

/-! # Reality of the normalized C.3 quartic on the real slice -/

public section

namespace TiltedIsing.Impl.Reference

open Filter Metric TwoBlock GMT20Parameters
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped Topology

private theorem star_limUnder_eq_of_eventually {f : ℝ → ℂ} {z : ℂ}
    (hz : Tendsto f atTop (𝓝 z)) (hf : ∀ᶠ L in atTop, star (f L) = f L) :
    star (limUnder atTop f) = limUnder atTop f := by
  rw [hz.limUnder_eq]
  exact tendsto_nhds_unique
    (((Complex.continuous_conj.tendsto z).comp hz).congr' hf) hz

/-- With convergence of the actual scalar kinetic readout through the supplied
depth, its reality propagates both conjugate symmetries on that same history.
The quartic needs its own volume convergence only at the depth being read. -/
theorem packet7C3NativeQuartic_real_of_volumeLimits (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ (g : ℝ) (j : ℕ), ‖(g : ℂ) / (P.discriminant : ℂ)‖ < γ →
      let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
      (∀ k ≤ j, ∃ Z : ℂ,
        Tendsto (fun L : ℝ => ((finiteLocalValues c L (V k L)).grad 1).2) atTop (𝓝 Z)) →
      (∃ Q : ℂ, Tendsto (fun L : ℝ => quarticKernel c L (V j L)) atTop (𝓝 Q)) →
      (packet7C3Quartic G g j).im = 0 := by
  intro P c
  obtain ⟨γ,hγ,H⟩ := packet7C3NativeUVRestart_conjugateModes G
  have hs : 0 < c/2 := (packet7C3_selectedTopCarrier G).1
  have hc : 0 < c := by linarith
  let er (L : ℝ) (hL : 0 < L) := packet7C3ModeRelabel packet7C3ReflectEquiv
    (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
  let ek (L : ℝ) : Equiv.Perm (Fin (irDim c L)) :=
    packet7C3ModeRelabel (Equiv.refl _) (fun _ => Iff.rfl) packet7C3ExchangeChirality
  have hLarge : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ (c/2)*L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_ge_atTop (1/(c/2))] with L hL hSide
    exact ⟨hL, by simpa only [mul_comm (c/2) L] using (div_le_iff₀ hs).mp hSide⟩
  refine ⟨γ,hγ,?_⟩
  intro g j hg V hKin hQuartic
  let z (k : ℕ) := P.scalarRatio (limitLocalValues c (V k))
  have hz (k : ℕ) (hk : k ≤ j)
      (hV : ∀ (L : ℝ) (hL : 0 < L), 1 ≤ (c/2)*L →
        packet7C3ConjugateModes (er L hL) (V k L) = V k L) : star (z k) = z k := by
    obtain ⟨Z,hZ⟩ := hKin k hk
    have hFix := star_limUnder_eq_of_eventually hZ (by
      filter_upwards [hLarge] with L hL
      have h := packet7C3FiniteGradTwo_conjugateReflect hc hL.1 (V k L) 1
      change ((finiteLocalValues c L (packet7C3ConjugateModes (er L hL.1) (V k L))).grad 1).2 =
        star (((finiteLocalValues c L (V k L)).grad 1).2) at h
      rw [hV L hL.1 hL.2] at h
      exact h.symm)
    change star (-(limUnder atTop fun L : ℝ => ((finiteLocalValues c L (V k L)).grad 1).2) /
      (P.sqrtDisc : ℂ)) = _
    rw [star_div₀, star_neg, hFix]
    simp only [Complex.star_def, Complex.conj_ofReal, z, scalarRatio, limitLocalValues]
  have hInv (k : ℕ) (hk : k ≤ j) :
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ (c/2)*L →
        packet7C3ConjugateModes (er L hL) (V k L) = V k L ∧
        packet7C3ConjugateModes (ek L) (V k L) = V k L := by
    induction k with
    | zero =>
      intro L hL hSide
      exact H g L hg hL hSide
    | succ k ih =>
      intro L hL hSide
      have hkj : k ≤ j := (Nat.le_succ k).trans hk
      obtain ⟨hr,hk'⟩ := ih hkj L hL hSide
      have hz' := hz k hkj (fun L hL hSide => (ih hkj L hL hSide).1)
      constructor
      · have h := packet7C3ConjugateModes_nativeShell_reflect P hc hL k (z k) (V k L)
        change packet7C3ConjugateModes (er L hL) (V (k+1) L) =
          logNormalized (partialWick (P.shellCovariance c L k (star (z k)))
            (expTrunc (substitute (gmt20NativeShellInput P c L (star (z k))
              (packet7C3ConjugateModes (er L hL) (V k L)))))) at h
        rw [hz', hr] at h
        exact h
      · have h := packet7C3ConjugateModes_nativeShell_exchange P c L k (z k) (V k L)
        change packet7C3ConjugateModes (ek L) (V (k+1) L) =
          logNormalized (partialWick (P.shellCovariance c L k (star (z k)))
            (expTrunc (substitute (gmt20NativeShellInput P c L (star (z k))
              (packet7C3ConjugateModes (ek L) (V k L)))))) at h
        rw [hz', hk'] at h
        exact h
  obtain ⟨Q,hQ⟩ := hQuartic
  have hq := star_limUnder_eq_of_eventually hQ (by
    filter_upwards [hLarge] with L hL
    have h := packet7C3QuarticKernel_conjugateExchange c L (V j L)
    change quarticKernel c L (packet7C3ConjugateModes (ek L) (V j L)) =
      star (quarticKernel c L (V j L)) at h
    rw [(hInv j le_rfl L hL.1 hL.2).2] at h
    exact h.symm)
  have hz' := hz j le_rfl fun L hL hSide => (hInv j le_rfl L hL hSide).1
  apply Complex.conj_eq_iff_im.mp
  change star ((limUnder atTop fun L : ℝ => quarticKernel c L (V j L)) / (1 + z j)^2) =
    (limUnder atTop fun L : ℝ => quarticKernel c L (V j L)) / (1 + z j)^2
  rw [star_div₀, star_pow, star_add, star_one, hq, hz']

/-- At the UV restart both volume limits are already available, so the
normalized quartic is real for small real coupling on every supplied chart. -/
theorem packet7C3NativeQuartic_zeroStop_real (G : AdaptedInfraredCutoffData) :
    ∃ R > 0, ∀ g : ℝ, |g| < R → (packet7C3Quartic G g 0).im = 0 := by
  let P := packet7C3Parameters G
  obtain ⟨γ,hγ,H⟩ := packet7C3NativeQuartic_real_of_volumeLimits G
  obtain ⟨Rq,hRq,Q,_,_,_,hQ⟩ := packet7C3WardUVRestart_quartic_tendsto_on_disc G
  obtain ⟨Rz,hRz,J,_,_,hJ⟩ := packet7C3WardUVRestart_kinetic_tendsto_on_disc G
  refine ⟨min (γ * P.discriminant) (min Rq Rz), lt_min (mul_pos hγ P.discriminant_pos)
    (lt_min hRq hRz), ?_⟩
  intro g hg
  have hΔ : 0 < P.discriminant := P.discriminant_pos
  have ht : ‖(g : ℂ) / (P.discriminant : ℂ)‖ < γ := by
    rw [norm_div, Complex.norm_real, Complex.norm_of_nonneg hΔ.le,
      div_lt_iff₀ hΔ, Real.norm_eq_abs]
    exact (lt_min_iff.mp hg).1
  have hq : (g : ℂ) ∈ ball 0 Rq :=
    mem_ball_zero_iff.mpr (by simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (lt_min_iff.mp (lt_min_iff.mp hg).2).1)
  have hz : (g : ℂ) ∈ ball 0 Rz :=
    mem_ball_zero_iff.mpr (by simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (lt_min_iff.mp (lt_min_iff.mp hg).2).2)
  apply H g 0 ht
  · intro k hk
    have h : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact ⟨J g, (hJ g hz).1⟩
  · exact ⟨Q g, hQ g hq⟩

/-- A chart-dependent real germ suffices on the entire common holomorphic
disc. Restriction to the real axis and the analytic identity theorem
avoid choosing a uniform radius for the separate symmetry proof. -/
theorem packet7C3Quartic_real_on_disc_of_real_germ
    (G : AdaptedInfraredCutoffData) (j : ℕ) {R : ℝ} (hR : 0 < R)
    (hA : AnalyticOnNhd ℂ (packet7C3ComplexQuartic G j) (ball 0 R))
    (hGerm : ∀ᶠ g : ℝ in 𝓝 0, (packet7C3Quartic G g j).im = 0) :
    ∀ g : ℝ, |g| < R → (packet7C3Quartic G g j).im = 0 := by
  have hReal : AnalyticOnNhd ℝ (fun g : ℝ => (packet7C3Quartic G g j).im) (ball 0 R) := by
    intro g hg
    have hg' : (g : ℂ) ∈ ball 0 R := by
      rwa [mem_ball_zero_iff, Complex.norm_real, ← mem_ball_zero_iff]
    have h := (Complex.imCLM.analyticAt _).comp
      ((hA _ hg').restrictScalars.comp (Complex.ofRealCLM.analyticAt g))
    change AnalyticAt ℝ (fun t : ℝ => (packet7C3ComplexQuartic G j t).im) g at h
    simpa only [packet7C3ComplexQuartic_real] using h
  have hEq := hReal.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℝ) R).isPreconnected (mem_ball_self hR) hGerm
  intro g hg
  exact hEq (mem_ball_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using hg))

/-- The selected scale-zero quartic has a common disc for holomorphy,
unit derivative, the linear bound and reality on the real diameter. -/
theorem packet7C3Selected_zeroStop_real_on_disc (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R A : ℝ, 0 < R ∧ 0 ≤ A ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b),
          let G := packet7C3SelectedChart P i
          let q := packet7C3ComplexQuartic G 0
          AnalyticOnNhd ℂ q (ball 0 R) ∧ HasDerivAt q 1 0 ∧
            (∀ g ∈ ball (0 : ℂ) R, ‖q g‖ ≤ A * ‖g‖) ∧
            ∀ g : ℝ, |g| < R → (packet7C3Quartic G g 0).im = 0 := by
  obtain ⟨S,hS,H⟩ := packet7C3Selected_zeroStop_on_disc support hsupport
  refine ⟨S,hS,?_⟩
  intro W s b P hs
  obtain ⟨R,A,hR,hA,H⟩ := H W s b P hs
  refine ⟨R,A,hR,hA,?_⟩
  intro i G q
  obtain ⟨ha,hd,hB⟩ := H i
  obtain ⟨r,hr,hlocal⟩ := packet7C3NativeQuartic_zeroStop_real G
  refine ⟨ha,hd,hB,packet7C3Quartic_real_on_disc_of_real_germ G 0 hR ha ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℝ) hr] with g hg
  exact hlocal g (by simpa only [mem_ball_zero_iff, Real.norm_eq_abs] using hg)

end TiltedIsing.Impl.Reference

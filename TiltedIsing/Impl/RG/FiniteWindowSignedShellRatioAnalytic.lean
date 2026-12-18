-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowJointShellAnalytic
import all TiltedIsing.Impl.RG.FiniteWindowSeedCoeffUVBridge
import TiltedIsing.Impl.RG.FiniteWindowTestedJetCalculus
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Analyticity of the tested scalar in the incoming ratio prefix -/

public section

open Filter Set TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The tested signed scalar is analytic in the finite prefix of incoming ratios
at a fixed period, on the trajectory's nonvanishing vacuum germ. -/
theorem packet9SignedShell_mixedDerivative_analyticAt_ratioPrefix
    (P : GMT20Parameters) (c g L : ℝ) (j : ℕ) {m : ℕ} (F : Fourier m)
    (z : Fin (j + 1) → ℂ)
    (hz : ∀ k, ‖z k‖ ≤ 1 / 2) :
    let extend (w : Fin (j + 1) → ℂ) (k : ℕ) := w ⟨min k j, by omega⟩
    let u t : UVCoords c L := fun S => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)
    AnalyticAt ℂ u 0 →
    (∀ k ≤ j, scalarPart (integrate (P.shellCovariance c L k (extend z k))
      (gmt20NativeShellInput P c L (extend z k)
        (gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian g (extend z) F k L 0))) ≠ 0) →
    AnalyticAt ℂ (fun w => gmt20MixedDerivative
      (gmt20SignedShellScalar P packet7C3UVProfile c packet7Gaussian g (extend w) F j L)) z := by
  classical
  intro extend u hUV hVac
  have he (w : Fin (j + 1) → ℂ) : (fun k : Fin (j + 1) => extend w k) = w := by
    funext k
    exact congrArg w (Fin.ext (min_eq_left (Nat.le_of_lt_succ k.isLt)))
  have hMap := shellMap_analyticAt_of_signedVacua P c g L j F (extend z)
    (fun k _ => hz _) hVac
  have hJoint : AnalyticAt ℂ (fun wt : (Fin (j+1) → ℂ) × (Fin m → ℂ) =>
      shellMap P c L j ((wt.1, u 0), u wt.2)) (z, (0 : Fin m → ℂ)) := by
    rw [he] at hMap
    have hArgs : AnalyticAt ℂ
        (fun wt : (Fin (j+1) → ℂ) × (Fin m → ℂ) => ((wt.1, u 0), u wt.2))
        (z, (0 : Fin m → ℂ)) := by
      exact (analyticAt_fst.prod analyticAt_const).prod (hUV.comp_of_eq analyticAt_snd rfl)
    exact hMap.comp_of_eq hArgs rfl
  let G (wt : (Fin (j+1) → ℂ) × (Fin m → ℂ)) := shellMap P c L j ((wt.1, u 0), u wt.2)
  have hG (w : Fin (j+1) → ℂ) :
      (fun t => G (w, t)) =
        gmt20SignedShellScalar P packet7C3UVProfile c packet7Gaussian g (extend w) F j L := by
    have h := shellMap_signed P c g L F (extend w) j
    dsimp only at h
    rw [he] at h
    exact h
  simp_rw [← hG]
  let v (i : Fin m) : Fin m → ℂ := Pi.single i 1
  let U (w : Fin (j+1) → ℂ) (t : Fin m → ℂ) := (w,t)
  obtain ⟨V, hV, hGV⟩ := hJoint.exists_mem_nhds_analyticOnNhd
  have hCenter : AnalyticAt ℂ (fun w : Fin (j+1) → ℂ => U w 0) z :=
    analyticAt_id.prod analyticAt_const
  have hTerms (p : OrderedFinpartition m) : AnalyticAt ℂ (fun w =>
      iteratedFDeriv ℂ p.length G (U w 0)
        (fun k => ((0 : Fin (j+1) → ℂ), iteratedFDeriv ℂ (p.partSize k)
          (id : (Fin m → ℂ) → (Fin m → ℂ)) 0 (v ∘ p.emb k)))) z := by
    have hAt : AnalyticAt ℂ (iteratedFDeriv ℂ p.length G) (U z 0) :=
      (hGV.iteratedFDeriv p.length) _ (mem_of_mem_nhds hV)
    have hComp : AnalyticAt ℂ (fun w => iteratedFDeriv ℂ p.length G (U w 0)) z :=
      hAt.comp_of_eq hCenter rfl
    exact ContinuousMultilinearMap.analyticAt_apply.comp (hComp.prod analyticAt_const)
  refine (Finset.univ.analyticAt_fun_sum fun p _ => hTerms p).congr ?_
  have hNear : ∀ᶠ w : Fin (j+1) → ℂ in 𝓝 z, U w 0 ∈ V :=
    hCenter.continuousAt.eventually_mem hV
  filter_upwards [hNear] with w hw
  symm
  change (iteratedFDeriv ℂ m (G ∘ U w) 0 v) = _
  have hU : ContDiffAt ℂ ⊤ (U w) 0 := contDiffAt_const.prodMk contDiffAt_id
  rw [iteratedFDeriv_comp_apply_sum ((hGV _ hw).contDiffAt.of_le le_top) (hU.of_le le_top)]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  funext k
  change iteratedFDeriv ℂ (p.partSize k) (fun t : Fin m → ℂ => (w, id t)) 0
    (v ∘ p.emb k) = _
  rw [iteratedFDeriv_prodMk contDiffAt_const contDiffAt_id le_top,
    iteratedFDeriv_const_of_ne (p.partSize_pos k).ne']
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

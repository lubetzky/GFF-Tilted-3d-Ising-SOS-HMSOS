-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSuppliedPlanarBaseline
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionHistoryBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumDistinctFieldEnvelope
import Mathlib.Tactic

/-! # Dominated projected field readouts on a general image carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Topology

/-- A joint coefficient majorant over relative source images and emitted
positions permits dominated convergence of the projected grid readout. -/
theorem allWord_gridSource_tendsto_of_coefficientMass
    {J Y : Type*} {L : Filter J} [L.NeBot] {n : ℕ}
    (F : GridModes n) (j : ℕ)
    (P : Algebra n →ₐ[ℂ] Algebra n)
    (X : J → SourceWord → Raw) (U : SourceWord → Raw)
    (word : Y → SourceWord) (I : Finset (Fin (2*n))) :
    let R (K : SourceWord → Raw) (d : ℕ) (a : Fin d → JetLeg)
        (t : Y × (Fin d → Pt)) :=
      K (word t.1) d a t.2
    let eval (K : SourceWord → Raw) :=
      ∑' f : Y, (monomialBasis n).coord I (P (F.source j (K (word f))))
    ∀ B : (d : ℕ) → (Fin d → JetLeg) → Y × (Fin d → Pt) → ℝ,
      (∀ d a, 2 ≤ d → Summable (B d a)) →
      (∀ V d a t, 2 ≤ d → ‖R (X V) d a t‖ ≤ B d a t) →
      (∀ d a t, 2 ≤ d → Tendsto (fun V => R (X V) d a t) L (𝓝 (R U d a t))) →
      Tendsto (fun V => eval (X V)) L (𝓝 (eval U)) := by
  classical
  intro R eval B hB hDom hPoint
  letI gridLimitSites := F.sites
  let M := Fin 4 × AddChar (Pt ⧸ F.period) ℂ
  let q (a : M) := finiteVolumeBBFGridMomentum F.period F.twist (infraredLabelFlavor a.1,a.2)
  let ψ (a : M) := finiteVolumeBBFGridField F.period F.index a.1 a.2
  let C := ((monomialBasis n).coord I).comp
    (P.comp (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow j)))).toLinearMap
  let sample (d : ℕ) (a : Fin d → M) (K : SourceWord → Raw) (f : Y) :=
    ∑ m : Fin d → JetMultiIndex,
      (∑' x, K (word f) d (fun i => ((a i).1,m i)) x *
        jetSymbolPhase (Prod.fst ∘ a) (q ∘ a) x) *
        jetWordMultiplier (Prod.fst ∘ a) m (q ∘ a)
  have hcoord (K : SourceWord → Raw) (f : Y) :
      (monomialBasis n).coord I (P (F.source j (K (word f)))) =
        ∑ k ∈ Finset.range (2*n), ∑ a : Fin (k+2) → M,
          (((k+2).factorial : ℂ)⁻¹ * sample (k+2) a K f) *
            C (ExteriorAlgebra.ιMulti ℂ (k+2) (ψ ∘ a)) := by
    unfold GridModes.source
    simp only [map_sum,map_smul,smul_eq_mul,sample,C,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
    rfl
  have hRead (K : SourceWord → Raw)
      (hK : ∀ d a t, 2 ≤ d → ‖R K d a t‖ ≤ B d a t) :
      eval K = ∑ k ∈ Finset.range (2*n), ∑ a : Fin (k+2) → M,
        ∑ m : Fin (k+2) → JetMultiIndex,
          let α (i : Fin (k+2)) := ((a i).1,m i)
          (((k+2).factorial : ℂ)⁻¹ * jetWordMultiplier (Prod.fst ∘ a) m (q ∘ a)) *
            C (ExteriorAlgebra.ιMulti ℂ (k+2) (ψ ∘ a)) *
              ∑' t, R K (k+2) α t * jetSymbolPhase (Prod.fst ∘ a) (q ∘ a) t.2 := by
    have hSum (d : ℕ) (hd : 2 ≤ d) (α : Fin d → JetLeg) (phase : (Fin d → Pt) → ℂ)
        (hphase : ∀ x, ‖phase x‖ = 1) :
        Summable (fun f => ∑' x, K (word f) d α x * phase x) ∧
        (∑' f, ∑' x, K (word f) d α x * phase x) = ∑' t, R K d α t * phase t.2 := by
      have hAbs : Summable (fun t => ‖R K d α t * phase t.2‖) := by
        simpa only [norm_mul, hphase, mul_one] using
          (hB d α hd).of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => hK d α t hd)
      exact ⟨hAbs.of_norm.prod, hAbs.of_norm.tsum_prod.symm⟩
    have hPhase {d : ℕ} (a : Fin d → M) (x : Fin d → Pt) :
        ‖jetSymbolPhase (Prod.fst ∘ a) (q ∘ a) x‖ = 1 := by
      unfold jetSymbolPhase
      simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      exact Complex.norm_exp_I_mul_ofReal _
    unfold eval
    simp_rw [hcoord,sample,Finset.mul_sum,Finset.sum_mul]
    have hFold (k : ℕ) (a : Fin (k+2) → M) (m : Fin (k+2) → JetMultiIndex) :=
      hSum (k+2) (by omega) (fun i => ((a i).1,m i))
        (jetSymbolPhase (Prod.fst ∘ a) (q ∘ a)) (hPhase a)
    rw [Summable.tsum_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [Summable.tsum_finsetSum]
      · apply Finset.sum_congr rfl
        intro a _
        rw [Summable.tsum_finsetSum]
        · apply Finset.sum_congr rfl
          intro m _
          simp_rw [show ∀ x y : ℂ, ((k+2).factorial : ℂ)⁻¹ * (x * y) *
              C (ExteriorAlgebra.ιMulti ℂ (k+2) (ψ ∘ a)) =
              (((k+2).factorial : ℂ)⁻¹ * y) * C (ExteriorAlgebra.ιMulti ℂ (k+2) (ψ ∘ a)) * x
            from fun x y => by ring, tsum_mul_left]
          exact congrArg (_ * ·) (hFold k a m).2
        · intro m _
          exact (((hFold k a m).1.mul_right _).mul_left _).mul_right _
      · intro a _
        exact summable_sum (fun m _ => (((hFold k a m).1.mul_right _).mul_left _).mul_right _)
    · intro k _
      exact summable_sum (fun a _ =>
        summable_sum (fun m _ => (((hFold k a m).1.mul_right _).mul_left _).mul_right _))
  have hU (d : ℕ) (a : Fin d → JetLeg) (t : Y × (Fin d → Pt))
      (hd : 2 ≤ d) : ‖R U d a t‖ ≤ B d a t :=
    le_of_tendsto (hPoint d a t hd).norm (Eventually.of_forall fun V => hDom V d a t hd)
  simp_rw [hRead U hU, hRead (X _) (hDom _)]
  apply tendsto_finset_sum
  intro k _
  apply tendsto_finset_sum
  intro a _
  apply tendsto_finset_sum
  intro m _
  apply Tendsto.const_mul
  apply tendsto_tsum_of_dominated_convergence (hB _ _ (by omega))
  · intro t
    exact (hPoint _ _ t (by omega)).mul_const _
  · apply Eventually.of_forall
    intro V t
    rw [norm_mul]
    have hphase : ‖jetSymbolPhase (Prod.fst ∘ a) (q ∘ a) t.2‖ = 1 := by
      unfold jetSymbolPhase
      simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      exact Complex.norm_exp_I_mul_ofReal _
    rw [hphase,mul_one]
    exact hDom _ _ _ _ (by omega)

end TiltedIsing.Impl.RG.Packet3

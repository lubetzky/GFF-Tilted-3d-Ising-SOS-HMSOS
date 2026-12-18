-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.HoneycombTorusParitySign
public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.Impl.RG.TorusFirstTreesFatRootedBound
public import TiltedIsing.Impl.RG.TorusFirstTreesFatPatchBound
public import TiltedIsing.Impl.RG.CoefficientRgStatementsWitnesses
import TiltedIsing.Impl.RG.FirstStepFamilyScale
import TiltedIsing.Impl.Transfer.HmsosCanonicalLawFreePressure
import Mathlib.Tactic

/-! # Rooted fat activity for the sampled ultraviolet integration -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG Dimers Filter
open scoped Classical ENNReal Topology

/-- The unsourced fat activity uses the slot bounds of the moving sampled
cumulant. The spatial charge accounts for the internal support traversal. -/
@[expose] noncomputable def hmsosSampledUVFatActivity {n t : ℕ}
    (S : SelectedPatchSupport n t) (J M d u s : ℝ) (coef det : ℂ) : ℝ :=
  ‖coef / det‖ * firstNodeCompletedEnvelope
    (fun _ : Fin n => J * Real.sqrt d) (fun _ => Real.sqrt (1 + u ^ 2))
    (fun i => if S.IsWhiteInterior i then J * Real.sqrt d else J / Real.sqrt d)
    (fun i => if S.IsWhiteInterior i then 1 else max 1 (3 * M / u)) *
    Real.exp (6 * s * (2 * n))

private theorem sampledUVFatActivity_le_of_costs
    {n t : ℕ} (S : SelectedPatchSupport n t) (J M d u s p η ε A : ℝ)
    (hJ : 0 ≤ J) (hA : 1 ≤ A)
    (hexc : J / Real.sqrt d + max 1 (3 * M / u) ≤ A)
    (hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η * n)
    (hη : 0 ≤ η) (coef det : ℂ)
    (hcoef : ‖coef‖ ≤ Real.exp (ε * n))
    (hdet : Real.exp ((p - η) * n) ≤ ‖det‖) :
    hmsosSampledUVFatActivity S J M d u s coef det ≤
      Real.exp ((-p + η + ε + (u ^ 2 + 2 * J * Real.sqrt d) +
        2 * η * Real.log A + 12 * s) * n) := by
  let E := torusFirstTreesPatchExceptionalSlots S (Equiv.refl (Fin n))
  have hE (i : Fin n) : i ∈ E ↔ ¬ S.IsWhiteInterior i := by
    change i ∈ Finset.univ.filter (fun j => ¬ S.IsWhiteInterior j) ↔ _
    rw [Finset.mem_filter]
    simp
  have hc : (E.card : ℝ) ≤ η * (2 * n) :=
    torusFirstTreesPatchExceptionalSlots_card_le_two S (Equiv.refl (Fin n)) η hη hcount
  have hb := firstNode_fat_completed_le_of_costs E
    (fun _ => J * Real.sqrt d) (fun _ => Real.sqrt (1 + u ^ 2))
    (fun i => if S.IsWhiteInterior i then J * Real.sqrt d else J / Real.sqrt d)
    (fun i => if S.IsWhiteInterior i then 1 else max 1 (3 * M / u))
    p η (ε / 2) u J d A coef det hJ hA (fun _ => by rw [add_comm])
    (fun i hi => by simp [not_not.mp ((hE i).not.mp hi), add_comm])
    (fun i hi => by simpa [(hE i).mp hi] using hexc) hc
    (by convert hcoef using 2; ring) hdet
  unfold hmsosSampledUVFatActivity
  apply (mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

/-- For the compact liquid weight region, the actual fat patterns have a
rooted sampled activity bound with an exponential size reserve. The upper
cutoff bound precedes the choice of the attained positive lower cutoff.
The determinant and both selected supports are the physical patch data.
The unsourced bound leaves the source multiplier for the marked root sum.

Statement (`thm:torus-first-step#torus-node-bounds`,
the proof of Theorem 5.15 [`thm:torus-first-step`]; `lem:finite-size-source-kernels#periodized-difference-and-marks`,
the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). The compact pressure floor and activity constants
precede temperature. Each active temperature has a common torus cutoff
before the parameter, weight, shape and twist. A selected chart has the
exact quotient supports of its fat pattern. Its positive determinant gain
applies also to twists with a zero of the full torus symbol. The rooted
mass reserves (p/16) per support site. -/
theorem hmsosSampledUVFatRootedActivity_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet) (J₀ M : ℝ) (hJ₀ : 0 ≤ J₀) :
    ∃ p dmax u smax : ℝ, 0 < p ∧ 0 < dmax ∧ 0 < u ∧ 0 < smax ∧
      (∀ w ∈ W.weights, p ≤ freeDimerPressure w) ∧
      ∀ dmin : ℝ, 0 < dmin →
      ∃ K : ℝ, 0 < K ∧
        ∀ᶠ β : ℝ in atTop, let D := F.slice β
          ∀ hβ : β ∈ D.betaRange,
          ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
            (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
            (w : LiquidHoneycombWeights), w ∈ W.weights →
          ∀ (d J s : ℝ), dmin ≤ d → d ≤ dmax → 0 ≤ J → J ≤ J₀ → 0 ≤ s → s ≤ smax →
          ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → (∀ j, ‖y j‖ = 1) →
            ∃ activity : RGTorusPattern T → ℝ≥0∞,
              (∀ P, C.torusFatPart T hT P = 0 → activity P = 0) ∧
              (∀ P, C.torusFatPart T hT P ≠ 0 →
                ∃ a b : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
                  ∃ (hB : Set.range S.black =
                      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
                    (hW : Set.range S.white =
                      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)),
                    n = P.1.card ∧
                    (∀ k : Fin t, ∃ V : Finset HexCoord,
                      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                        ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                          (fun j : Fin 3 => honeycombNeighborCoord x j)) : Set HexCoord)) ∧
                      ∀ i, S.patch i = some k → S.black i ∈ V ∧ S.white i ∈ V) ∧
                    let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
                    let det := (rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
                    det ≠ 0 ∧ activity P = ENNReal.ofReal (hmsosSampledUVFatActivity S J M d u s
                      (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P) det)) ∧
              ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
                (∑' P, if root ∈ rgTorusPatternSupport P then activity P *
                  TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p / 16))
                    (rgTorusPatternSupport P) else 0) ≤
                  ENNReal.ofReal (K * Real.exp (-(3 * p / 32) * D.fatSize β)) := by
  obtain ⟨p, hp, hpressure⟩ := hmsosCanonicalFreePressure_lower W
  let dmax := firstStepFamilyMarginScale p J₀
  let u := Real.sqrt (p / 16)
  let smax := p / 384
  have hdmax : 0 < dmax := firstStepFamilyMarginScale_pos hp
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have huSq : u ^ 2 = p / 16 := Real.sq_sqrt (by positivity)
  refine ⟨p, dmax, u, smax, hp, hdmax, hu, by positivity, hpressure, ?_⟩
  intro dmin hdmin
  let A := J₀ / Real.sqrt dmin + max 1 (3 * M / u)
  have hA : 1 ≤ A := by
    exact (le_max_left _ _).trans (le_add_of_nonneg_left (by positivity))
  have hlog : 0 ≤ Real.log A := Real.log_nonneg hA
  let η := min (p / 16) (p / (32 * (Real.log A + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηp : η ≤ p / 16 := min_le_left _ _
  have hηlog : 2 * η * Real.log A ≤ p / 16 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32 * (Real.log A + 1))).mp
      (min_le_right (p / 16) (p / (32 * (Real.log A + 1))))
    nlinarith [hη.le]
  obtain ⟨ε₀, R₀, hpatch⟩ := torusEntropyPatchesNode_uniformWeights_of_shape
    (max 1 F.shapeConstant) (zero_lt_one.trans_le (le_max_left _ _)) hexistence hparity η hη
  obtain ⟨K, hK, hroot⟩ := torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope F
    (p / 2) (p / 16) (by positivity) (by positivity) (by linarith)
  have heps : ∀ᶠ β in atTop, (F.slice β).epsilon β < min ε₀.val (p / 32) :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε₀.property (by positivity))
  have hrad : ∀ᶠ β in atTop, 2 * R₀.val ≤ (F.slice β).fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  refine ⟨K, hK, ?_⟩
  filter_upwards [hroot, heps, hrad] with β hroot heps hrad
  intro D hβ
  obtain ⟨Nroot, hroot⟩ := hroot hβ
  obtain ⟨Npatch, hpatch⟩ := hpatch ⟨D.epsilon β, D.epsilon_pos β hβ⟩
    ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβ) (by norm_num)⟩
    (heps.le.trans (min_le_left _ _)) (by dsimp; linarith)
  refine ⟨max Nroot Npatch, ?_⟩
  intro ξ hξ C w hw d J s hdl hdu hJ hJJ _hs hss T hT hN y hy₀ hy
  have hshape := ((D.bounded_shape T hT).trans (F.shapeConstant_bound β hβ)).trans
    (le_max_right 1 F.shapeConstant)
  have hexceptional : J / Real.sqrt d + max 1 (3 * M / u) ≤ A := by
    exact add_le_add ((div_le_div_of_nonneg_right hJJ (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left hJ₀ (Real.sqrt_pos.mpr hdmin) (Real.sqrt_le_sqrt hdl))) le_rfl
  have hsmall : 2 * J * Real.sqrt d ≤ p / 16 := by
    have h := (firstStepFamilyMarginScale_spec hp (hdmin.le.trans hdl) hdu hJJ).2
    linarith
  have heps' : D.epsilon β ≤ p / 32 := heps.le.trans (min_le_right _ _)
  let select P (hP : C.torusFatPart T hT P ≠ 0) :=
    hpatch w T hshape ((le_max_right _ _).trans hN) P (C.torus_fat_shape T hT P hP)
  have hchoice (P : RGTorusPattern T) (hP : C.torusFatPart T hT P ≠ 0) :
      ∃ value : ℝ≥0∞, value ≤ ENNReal.ofReal (Real.exp (-(p / 2) * rgTorusPatternSize P)) ∧
        ∃ a b : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
          ∃ (hB : Set.range S.black =
              ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
            (hW : Set.range S.white =
              ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)),
            n = P.1.card ∧
            (∀ k : Fin t, ∃ V : Finset HexCoord,
              Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                  (fun j : Fin 3 => honeycombNeighborCoord x j)) : Set HexCoord)) ∧
              ∀ i, S.patch i = some k → S.black i ∈ V ∧ S.white i ∈ V) ∧
            let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
            let det := (rgTorusPatchMatrix ST
              (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
            det ≠ 0 ∧ value = ENNReal.ofReal (hmsosSampledUVFatActivity S J M d u s
              (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P) det) := by
    obtain ⟨a, b, n, t, S, ST, hn, hB, hW, rfl, hcharts, _, hcount, hgain⟩ := select P hP
    let det := (rgTorusPatchMatrix (torusEntropyPatches_quotientPatchSupport T a b P S hB hW)
      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
    let coef := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P
    have hgain' : Real.exp ((freeDimerPressure w - η) * n) ≤ ‖det‖ := by
      rw [hn]
      exact (hgain y hy₀ (hy 1) (hy 2)).1
    have hdet : det ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hgain')
    have hcoef : ‖coef‖ ≤ Real.exp (D.epsilon β * n) := by
      dsimp only [coef]
      rw [hn, rgTorusLabelledFatCoefficient, norm_mul]
      have hpart : ‖((C.torusFatPart T hT P : ℝ) : ℂ)‖ ≤ D.torusFatEnvelope β ξ T hT P := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using C.torus_fat_bound T hT P
      calc
        _ ≤ D.torusFatEnvelope β ξ T hT P * 1 :=
          mul_le_mul hpart (rgBerezinPatternEdgeProduct_norm_le_one w y hy P)
            (norm_nonneg _) ((norm_nonneg _).trans hpart)
        _ ≤ _ := by simpa [rgTorusPatternSize] using D.torus_fat_envelope β hβ ξ hξ T hT P
    have hgp : Real.exp ((p - η) * n) ≤ ‖det‖ := by
      apply le_trans _ hgain'
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (sub_le_sub_right (hpressure w hw) η)
        (Nat.cast_nonneg _))
    have hb := sampledUVFatActivity_le_of_costs S J M d u s p η (D.epsilon β) A
      hJ hA hexceptional (hn ▸ hcount) hη.le coef det hcoef hgp
    refine ⟨ENNReal.ofReal (hmsosSampledUVFatActivity S J M d u s coef det), ?_,
      a, b, n, t, S, hB, hW, hn, hcharts, hdet, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    rw [show rgTorusPatternSize P = n from hn.symm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    dsimp [smax] at hss
    linarith
  let activity (P : RGTorusPattern T) : ℝ≥0∞ :=
    if hP : C.torusFatPart T hT P ≠ 0 then Classical.choose (hchoice P hP) else 0
  have hzero P (hP : C.torusFatPart T hT P = 0) : activity P = 0 := by simp [activity, hP]
  have hpoint P : activity P ≤ ENNReal.ofReal (Real.exp (-(p / 2) * rgTorusPatternSize P)) := by
    by_cases hP : C.torusFatPart T hT P ≠ 0
    · simpa only [activity, dite_eq_left hP] using (Classical.choose_spec (hchoice P hP)).1
    · rw [hzero P (not_not.mp hP)]
      exact bot_le
  refine ⟨activity, hzero, fun P hP => ?_, fun root => ?_⟩
  · simpa only [activity, dite_eq_left hP] using (Classical.choose_spec (hchoice P hP)).2
  · simpa only [show -(p / 2 - 2 * (p / 16)) / 4 = -(3 * p / 32) by ring] using
      hroot ξ hξ C T hT ((le_max_left _ _).trans hN) activity hzero hpoint root

end TiltedIsing.Impl.Transfer

end

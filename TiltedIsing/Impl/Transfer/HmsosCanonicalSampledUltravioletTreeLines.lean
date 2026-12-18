-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSpatial
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFParentRows
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletWinding
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLifts
import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # Coherent lifts of the sampled ultraviolet tree lines -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped Classical

/-- The planar ultraviolet line in the quotient gauge. Its phase uses
the whole displacement, so every period image has the correct twist. -/
@[expose] noncomputable def hmsosSampledUVPlanarLine
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (y : Fin 3 → ℂ) (x : HexCoord) : ℂ :=
  (torusFirstStepOrientationCharacter y x)⁻¹ * dressedSourceFastSpatialMatrixElement F z x

private theorem sampledUVPlanarLine_weightedMass_of_spatialDecay
    (M c : ℝ) (hM : 0 < M) (hc : 0 < c) :
    ∃ κ B : ℝ, 0 < κ ∧ 0 < B ∧
      ∀ (F : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
        (∀ x : HexCoord, ‖dressedSourceFastSpatialMatrixElement F z x‖ ≤
          M * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2)))) →
        ∀ y : Fin 3 → ℂ,
          let W (x : HexCoord) := ‖hmsosSampledUVPlanarLine F z y x‖ *
            Real.exp (κ * Real.sqrt ‖rgIntegerDisplacement x‖)
          Summable W ∧ (∑' x, W x) ≤ B := by
  obtain ⟨C, hC, hcSum⟩ := infrared_exp_sqrt_lattice_sum (c / 2) 1 (by positivity) one_pos
  obtain ⟨hsum, hsumLe⟩ := hcSum 1 one_pos le_rfl
  simp only [one_mul, one_pow, div_one] at hsum hsumLe
  refine ⟨c / 2, M * C, by positivity, by positivity, ?_⟩
  intro F z hspatial y W
  let g (x : HexCoord) := Real.exp (-(c / 2) * Real.sqrt (momentumNorm (x.1, x.2)))
  have hmajor (x : HexCoord) : W x ≤ M * g x := by
    dsimp only [W, hmsosSampledUVPlanarLine, g]
    rw [norm_mul, norm_inv, torusFirstStepOrientationCharacter_norm, inv_one, one_mul]
    calc
      _ ≤ (M * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2)))) *
          Real.exp ((c / 2) * Real.sqrt (momentumNorm (x.1, x.2))) :=
        mul_le_mul (hspatial x)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (momentumProductNorm_le (rgIntegerDisplacement x))) (by positivity)))
          (Real.exp_pos _).le (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hf : Summable W := (hsum.mul_left M).of_nonneg_of_le
    (fun _ => by dsimp [W]; positivity) hmajor
  exact ⟨hf, (hf.tsum_le_tsum hmajor (hsum.mul_left M)).trans
    (tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left hsumLe hM.le))⟩

private theorem sampledUVPlanarLine_hasSum_at_lift
    (T : RGTorusShape) (y : Fin 3 → ℂ) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hs : Summable (fun x => ‖hmsosSampledUVPlanarLine F z y x‖)) (b w : HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    HasSum (fun γ : Γ => hmsosSampledUVPlanarLine F z y (w - b + γ.val))
      ((torusFirstStepModeGauge y)⁻¹ * hmsosSampledUVSiteCovariance T y (sourceFastSetup F z)
        (torusFirstStepBlackModeIndex T (b : HexCoord ⧸ Γ))
        (torusFirstStepWhiteModeIndex T (w : HexCoord ⧸ Γ))) := by
  intro Γ
  let f := hmsosSampledUVPlanarLine F z y
  let χ := torusFirstStepOrientationCharacter y
  let B := torusFirstStepBlackModeIndex T (b : HexCoord ⧸ Γ)
  let W := torusFirstStepWhiteModeIndex T (w : HexCoord ⧸ Γ)
  let C := hmsosSampledUVSiteCovariance T y (sourceFastSetup F z) B W
  have he : Function.Injective (fun γ : Γ => w - b + γ.val) :=
    fun _ _ h => Subtype.ext (add_left_cancel h)
  have hsum : Summable (fun γ : Γ => f (w - b + γ.val)) :=
    (hs.comp_injective he).of_norm
  have hvalue := hmsosSampledUVSiteCovariance_eq_localImage T y F z
    (b : HexCoord ⧸ Γ) (w : HexCoord ⧸ Γ) (w - b) (QuotientAddGroup.mk_sub Γ w b)
  change χ (w - b) * (torusFirstStepModeGauge y)⁻¹ * C = _ at hvalue
  have hphase : χ (w - b) ≠ 0 := (χ.val_isUnit _).ne_zero
  convert hsum.hasSum using 1
  change (torusFirstStepModeGauge y)⁻¹ * C = ∑' γ : Γ, f (w - b + γ.val)
  calc
    _ = (χ (w - b))⁻¹ * (χ (w - b) * (torusFirstStepModeGauge y)⁻¹ * C) := by
      rw [mul_assoc (χ (w - b)), inv_mul_cancel_left₀ hphase]
    _ = _ := by
      rw [hvalue, firstStepTwistedImageSum, ← tsum_mul_left]
      apply tsum_congr
      intro γ
      simp only [f, χ, hmsosSampledUVPlanarLine, AddChar.compAddMonoidHom_apply,
        AddSubgroup.coe_subtype, AddChar.inv_apply, AddChar.map_neg_eq_inv,
        AddChar.map_add_eq_mul, mul_inv]
      simp only [mul_assoc, mul_left_comm]

private theorem sampledUVSelectedTree_reindex
    (Γ : AddSubgroup HexCoord) (f : HexCoord → ℂ) (J : HexCoord → HexCoord → ℂ)
    (κ B : ℝ) (hκ : 0 ≤ κ)
    (hs : Summable (fun x => ‖f x‖ * Real.exp (κ * Real.sqrt ‖rgIntegerDisplacement x‖)))
    (hsum : (∑' x, ‖f x‖ * Real.exp (κ * Real.sqrt ‖rgIntegerDisplacement x‖)) ≤ B)
    (hline : ∀ b w, HasSum (fun γ : Γ => f (w - b + γ.val)) (J b w))
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (x : Fin (q + q + n) → HexCoord) :
    let Z := {η : Fin (r + 1) → Γ // η root = 0}
    let lifted (η : Z) j := x j + (η.val (a.owner j)).val
    let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let w (j : Fin q) := Fin.castAdd n (Fin.natAdd q j)
    let P (η : Z) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => f (lifted η (w j) - lifted η (b i))
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j => J (x (b i)) (x (w j))
    let length (η : Z) := ∑ i : Fin h.1.val.toList.length,
      Real.sqrt ‖rgIntegerDisplacement
        (lifted η (w (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)) -
          lifted η (b (jetKernelOneStepHistoryBlackEmbedding h.2.val i)))‖
    let weight (η : Z) := ‖contractionCovarianceProduct (P η) h.2.val‖ *
      Real.exp (κ * length η)
    HasSum (fun η => contractionCovarianceProduct (P η) h.2.val)
      (contractionCovarianceProduct C h.2.val) ∧
      Summable weight ∧ (∑' η, weight η) ≤ B ^ h.1.val.toList.length := by
  intro Z lifted b w P C length weight
  let H := Fin h.1.val.toList.length
  let black (i : H) := b (jetKernelOneStepHistoryBlackEmbedding h.2.val i)
  let white (i : H) := w (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)
  let D (i : H) := x (white i) - x (black i)
  let L (i : H) (γ : Γ) := f (D i + γ.val)
  let W (i : H) (γ : Γ) := ‖L i γ‖ * Real.exp (κ * Real.sqrt ‖rgIntegerDisplacement (D i + γ.val)‖)
  have hrestrict (i : H) : Function.Injective (fun γ : Γ => D i + γ.val) :=
    fun _ _ he => Subtype.ext (add_left_cancel he)
  have hW (i : H) : Summable (W i) := hs.comp_injective (hrestrict i)
  have hWB (i : H) : (∑' γ, W i γ) ≤ B := by
    have hle := (hW i).tsum_le_tsum_of_inj (fun γ : Γ => D i + γ.val) (hrestrict i)
      (fun x _ => mul_nonneg (norm_nonneg (f x))
        (Real.exp_pos (κ * Real.sqrt ‖rgIntegerDisplacement x‖)).le)
      (fun γ => show W i γ ≤ ‖f (D i + γ.val)‖ *
        Real.exp (κ * Real.sqrt ‖rgIntegerDisplacement (D i + γ.val)‖) from le_rfl) hs
    exact hle.trans hsum
  have hbare (x : HexCoord) : ‖f x‖ ≤ ‖f x‖ * Real.exp (κ * Real.sqrt ‖rgIntegerDisplacement x‖) :=
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
  have hnorm : Summable (fun x => ‖f x‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hbare
  have hL (i : H) : Summable (fun γ => ‖L i γ‖) := hnorm.comp_injective (hrestrict i)
  have hlines (i : H) : HasSum (L i)
      (C (jetKernelOneStepHistoryBlackEmbedding h.2.val i)
        (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)) :=
    hline (x (black i)) (x (white i))
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let hG : G.Connected := (wickSpanningTrees_isTree h.1.property).connected
  let ix := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  let E : Z ≃ (H → Γ) :=
    (finiteVolumeBBFAnchorImageEquiv G hG root
      (fun v => a.owner (white (ix v)) = v.val) (fun _ => (0 : Γ))).trans
      (Equiv.piCongrLeft (fun _ => Γ) ix)
  have hcoords (η : Z) (i : H) : E η i =
      η.val (a.owner (white i)) - η.val (a.owner (black i)) := by
    obtain ⟨v, rfl⟩ := ix.surjective i
    change (Equiv.piCongrLeft (fun _ => Γ) ix) _ (ix v) = _
    rw [Equiv.piCongrLeft_apply_apply]
    simpa only [zero_sub, neg_zero, zero_add] using
      finiteVolumeBBFAnchorImageEquiv_apply G hG root
        (fun v => a.owner (white (ix v))) (fun v => a.owner (black (ix v)))
        (fun v => (jetKernelOneStep_parent_slot_owners a h root v).elim
          (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩))
        (fun _ => 0) (fun _ => 0) η v
  have hshift (η : Z) (i : H) : D i + (E η i).val = lifted η (white i) - lifted η (black i) := by
    rw [hcoords]
    change x (white i) - x (black i) + (_ - _) = (_ + _) - (_ + _)
    abel
  have hprod (η : Z) : (∏ i, L i (E η i)) = contractionCovarianceProduct (P η) h.2.val := by
    rw [jetKernelOneStep_history_covariance_prod]
    exact Finset.prod_congr rfl (fun i _ => congrArg f (hshift η i))
  have hweight (η : Z) : (∏ i, W i (E η i)) = weight η := by
    simp only [W, Finset.prod_mul_distrib, ← norm_prod, hprod, ← Real.exp_sum,
      ← Finset.mul_sum, hshift, weight, length, white, black, H]
  have hsumProd := jetWick_split_product_hasSum L _ hL hlines
  have hweights := jetKernelOneStep_fintype_product_rows W (fun _ => B)
    (fun _ _ => by dsimp [W]; positivity) hW hWB
  refine ⟨?_, (hweights.1.comp_injective E.injective).congr hweight, ?_⟩
  · rw [jetKernelOneStep_history_covariance_prod]
    exact (E.hasSum_iff.mpr hsumProd).congr_fun (fun η => (hprod η).symm)
  · simp_rw [← hweight]
    rw [E.tsum_eq (fun γ => ∏ i, W i (γ i))]
    simpa only [H, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hweights.2

set_option backward.isDefEq.respectTransparency false in
/-- Exact sum of the moving sampled UV tree product over pinned lifts of
its vertex anchors. The occurrence family includes retained fields. The
weighted mass uses the actual tree displacements and the same twist
on every planar line. Its constants precede the chart, torus, twist and
history (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSelectedTree_hasSum_of_spatialDecay
    (M c : ℝ) (hM : 0 < M) (hc : 0 < c) :
    ∃ κ B : ℝ, 0 < κ ∧ 0 < B ∧
      ∀ (F : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
        (∀ x : HexCoord, ‖dressedSourceFastSpatialMatrixElement F z x‖ ≤
          M * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2)))) →
        ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (r q n : ℕ)
          (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (root : Fin (r + 1)) (x : Fin (q + q + n) → HexCoord),
          let Γ := torusFirstStepModePeriodLattice T
          let Z := {η : Fin (r + 1) → Γ // η root = 0}
          let lifted (η : Z) j := x j + (η.val (a.owner j)).val
          let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
          let w (j : Fin q) := Fin.castAdd n (Fin.natAdd q j)
          let P (η : Z) : Matrix (Fin q) (Fin q) ℂ :=
            fun i j => hmsosSampledUVPlanarLine F z y (lifted η (w j) - lifted η (b i))
          let C : Matrix (Fin q) (Fin q) ℂ := fun i j =>
            (torusFirstStepModeGauge y)⁻¹ *
              hmsosSampledUVSiteCovariance T y (sourceFastSetup F z)
                (torusFirstStepBlackModeIndex T (x (b i) : HexCoord ⧸ Γ))
                (torusFirstStepWhiteModeIndex T (x (w j) : HexCoord ⧸ Γ))
          let length (η : Z) := ∑ i : Fin h.1.val.toList.length,
            Real.sqrt ‖rgIntegerDisplacement
              (lifted η (w (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)) -
                lifted η (b (jetKernelOneStepHistoryBlackEmbedding h.2.val i)))‖
          let weight (η : Z) := ‖contractionCovarianceProduct (P η) h.2.val‖ *
            Real.exp (κ * length η)
          HasSum (fun η => contractionCovarianceProduct (P η) h.2.val)
            (contractionCovarianceProduct C h.2.val) ∧
            Summable weight ∧ (∑' η, weight η) ≤ B ^ h.1.val.toList.length := by
  obtain ⟨κ, B, hκ, hB, hmass⟩ := sampledUVPlanarLine_weightedMass_of_spatialDecay M c hM hc
  refine ⟨κ, B, hκ, hB, ?_⟩
  intro F z hspatial T y r q n a h root x Γ Z lifted b w P C length weight
  obtain ⟨hs, hsum⟩ := hmass F z hspatial y
  let f := hmsosSampledUVPlanarLine F z y
  have hf : Summable (fun x => ‖f x‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x =>
      le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity)))
  let J (b w : HexCoord) := (torusFirstStepModeGauge y)⁻¹ *
    hmsosSampledUVSiteCovariance T y (sourceFastSetup F z)
      (torusFirstStepBlackModeIndex T (b : HexCoord ⧸ Γ))
      (torusFirstStepWhiteModeIndex T (w : HexCoord ⧸ Γ))
  exact sampledUVSelectedTree_reindex Γ f J κ B hκ.le hs hsum
    (sampledUVPlanarLine_hasSum_at_lift T y F z hf) a h root x

end TiltedIsing.Impl.Transfer

end

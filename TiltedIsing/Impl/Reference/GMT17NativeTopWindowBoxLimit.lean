-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowBoxWords
public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowLiftedProbes
import all TiltedIsing.Impl.Reference.GMT17NativeTopWindowSupport
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.Tactic

/-! # Period limit on a fixed contour box for a rooted ordered probe -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster GMT20Parameters
open Filter Topology
open scoped ENNReal

/-- The complete set of incoming positions of a confined contour tuple. -/
noncomputable def topBoxContourPositions {N s : ℕ} (σ : Fin (s + 1) → TopBoxContour N) :
    Finset Position :=
  Finset.univ.biUnion fun i => Finset.univ.image (σ i).sites

private theorem topBoxContourPositions_mem {N s : ℕ} (σ : Fin (s + 1) → TopBoxContour N)
    (i : Fin (s + 1)) (j : Fin (σ i).degree) :
    (σ i).sites j ∈ topBoxContourPositions σ :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩

/-- The clipped geometrical set on the common box agrees with the actual
torus diameter once the period is large enough. -/
theorem topBoxContour_clip_of_large_period {N n s M : ℕ} {d : ℝ}
    (h : 2 * N + 2 ≤ side n + 1) (hM : 2 * M ≤ n + 2)
    (σ : Fin (s + 1) → TopBoxContour N)
    (hbox : ∀ p ∈ topBoxContourPositions σ, |p.1| ≤ (M : ℤ) ∧ |p.2| ≤ (M : ℤ)) :
    topContourClip d (fun i => (σ i).reduce h) ↔
      ENNReal.ofReal (1 + Metric.diam (realPosition '' (↑(topBoxContourPositions σ) : Set Position))) <
        ENNReal.ofReal (1 + d) := by
  classical
  have he : Finset.univ.biUnion (fun i => topFiniteContourSupport ((σ i).reduce h)) =
      (topBoxContourPositions σ).image (fun p => taylorTorusPoint (side n : ℝ) (realPosition p)) := by
    simp only [topFiniteContourSupport_reduce_eq, topBoxContourPositions, Finset.biUnion_image,
      Finset.image_image, Function.comp_def]
  rw [topContourClip, he, Finset.coe_image]
  have hd := diam_image_eq_of_dist (topBoxContourPositions σ)
    (fun p => taylorTorusPoint (side n : ℝ) (realPosition p)) realPosition (fun a ha b hb => by
      rw [dist_nativeTorusPoint_eq_box n M hM a b (hbox a ha) (hbox b hb),
        dist_eq_norm, norm_sub_rev])
  rw [hd]

private theorem finite_positions_have_box (S : Finset Position) :
    ∃ M : ℕ, ∀ p ∈ S, |p.1| ≤ (M : ℤ) ∧ |p.2| ≤ (M : ℤ) := by
  let f (p : Position) := max p.1.natAbs p.2.natAbs
  refine ⟨S.sup f, fun p hp => ?_⟩
  have h : f p ≤ S.sup f := Finset.le_sup (f := f) hp
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
  exact_mod_cast (max_le_iff.mp h)

/-- Ordered coefficient of the fixed contour cumulant on the plane
charged probe space, including both the insertion and output factorials. -/
noncomputable def topBoxPlaneContourCoefficient {N s m : ℕ}
    (v : ℝ) (σ : Fin (s + 1) → TopBoxContour N) (w : Fin (2 * m) → Leg) : ℂ :=
  let J := Σ i : Fin (s + 1), Fin (σ i).degree × Fin 4
  let f := Fintype.equivFin J
  let a (k : Fin (Fintype.card J)) : Leg :=
    let j := f.symm k
    ((σ j.1).sites j.2.1, j.2.2)
  let W (i : Fin (s + 1)) := ExteriorAlgebra.ιMulti ℂ (σ i).degree (fun j =>
    (∑ γ : Fin 4, constantSiteVector ((σ i).sites j) γ •
      duplicateMajorana (Fintype.card J) (Pi.single (f ⟨i, j, γ⟩) 1),
    fun t => if (σ i).sites j = (w t).1 then constantSiteVector ((σ i).sites j) (w t).2 else 0))
  (∏ i, (σ i).activity v) * ((((2 * m).factorial : ℂ)⁻¹ * ((s + 1).factorial : ℂ)⁻¹) *
    topCoefficient m (gaussianCovarianceJointCumulant
      (Matrix.of fun i j => planeCovariance 0 0 (a i) (a j) / 2) W))

private theorem topBoxPlaneContourCoefficient_tendsto {N s m : ℕ} (v : ℝ)
    (σ : Fin (s + 1) → TopBoxContour N) (w : Fin (2 * m) → Leg) :
    Tendsto (fun n : ℕ =>
      (∏ i, (σ i).activity v) * liftedKernel n w
        (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
          (siteMixedLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
            (fun i => ExteriorAlgebra.ιMulti ℂ (σ i).degree (fun j => chargedBareLeg n ((σ i).sites j))))))
      atTop (𝓝 (topBoxPlaneContourCoefficient v σ w)) := by
  classical
  let J := Σ i : Fin (s + 1), Fin (σ i).degree × Fin 4
  let f := Fintype.equivFin J
  let a (k : Fin (Fintype.card J)) : Leg :=
    let j := f.symm k
    ((σ j.1).sites j.2.1, j.2.2)
  have hf (i : Fin (s + 1)) (j : Fin (σ i).degree) (γ : Fin 4) :
      a (f ⟨i, j, γ⟩) = ((σ i).sites j, γ) :=
    congrArg (fun t : J => ((σ t.1).sites t.2.1, t.2.2)) (f.symm_apply_apply ⟨i, j, γ⟩)
  obtain ⟨M, hM⟩ := finite_positions_have_box
    (topBoxContourPositions σ ∪ Finset.univ.image (fun j => (w j).1))
  have hp (i : Fin (s + 1)) (j : Fin (σ i).degree) :=
    hM _ (Finset.mem_union_left _ (topBoxContourPositions_mem σ i j))
  have hw (j : Fin (2 * m)) :=
    hM _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  exact (topLiftedContourCumulant_tendsto (fun i => (σ i).degree) (fun i => (σ i).sites)
    w a (fun i j γ => f ⟨i, j, γ⟩) hf M hp hw).const_mul (∏ i, (σ i).activity v)

private theorem topBoxContour_output_box_of_clip {m : ℕ}
    (w : Fin (2 * m) → Leg) (hw : Function.Injective w) :
    ∀ᶠ n : ℕ in atTop, Function.Injective (fun i => chargedExternalLeg n (w i)) := by
  classical
  obtain ⟨M, hM⟩ := finite_positions_have_box (Finset.univ.image fun j => (w j).1)
  filter_upwards [eventually_ge_atTop M] with n hn i j he
  apply hw
  change chargedExternalLeg n (w i) = chargedExternalLeg n (w j) at he
  have hs : nativeFastSiteEquiv n (reduceSite n (w i).1, (w i).2) =
      nativeFastSiteEquiv n (reduceSite n (w j).1, (w j).2) := by
    have hgi : genSite (chargedExternalLeg n (w i)) =
        nativeFastSiteEquiv n (reduceSite n (w i).1, (w i).2) :=
      genSite_reduceChargedLeg n (w i, true)
    have hgj : genSite (chargedExternalLeg n (w j)) =
        nativeFastSiteEquiv n (reduceSite n (w j).1, (w j).2) :=
      genSite_reduceChargedLeg n (w j, true)
    rw [← hgi, ← hgj, he]
  have hs' := (nativeFastSiteEquiv n).injective hs
  exact Prod.ext (reduceSite_injOn_box n M (by omega)
    (hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) (congrArg Prod.fst hs')) (congrArg (fun t : Site n × Fin 4 => t.2) hs')

end TiltedIsing.Impl.Reference.GMT17Native

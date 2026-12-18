-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentRows
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponents

import Mathlib.Tactic

/-! # Exact contracted jet powers on grouped sine fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- Row and column scalars factor out of the signed channel once per
contracted occurrence, including the selected lines and the full BBF
interpolated minor. -/
theorem wickHistory_channel_scale_slots {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (A B : Fin q → ℂ) (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexBBFChannel d (fun i j => A i * B j * C i j) h.1.val h.2.val =
      ((∏ i, A i) * ∏ j, B j) *
        renormalizedVertexBBFChannel d C h.1.val h.2.val := by
  have he := wickHistory_sum_channel d h (A := Unit) (B := Unit)
    (fun i _ => A i) (fun j _ => B j) (fun i j _ _ => C i j)
  simpa only [Finset.univ_unique, Finset.sum_singleton] using he.symm

/-- For fixed contracted labels the same inverse jet power factors out
of every displaced channel in the fibre. Transporting to the rescaled
pairing cancels the contracted jet powers of the unrescaled line and
Gram estimates, leaving the displacement factors available. -/
theorem wickHistory_channel_jetPairing_of_labels {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (s : ℝ)
    (l m : Fin q → JetLeg) (x y : Fin q → Pt) :
    let u := jetWordOrder l + jetWordOrder m
    renormalizedVertexBBFChannel d
      (fun i j => jetKernelOneStepJetPairing s g (l i, x i) (m j, y j))
      h.1.val h.2.val =
      ((s : ℂ) ^ u)⁻¹ *
        renormalizedVertexBBFChannel d (fun i j => g (l i, x i) (m j, y j)) h.1.val h.2.val := by
  intro u
  let A (i : Fin q) := ((s : ℂ) ^ (l i).2.order)⁻¹
  let B (i : Fin q) := ((s : ℂ) ^ (m i).2.order)⁻¹
  let C : Matrix (Fin q) (Fin q) ℂ := fun i j => g (l i, x i) (m j, y j)
  change renormalizedVertexBBFChannel d (fun i j => A i * B j * C i j) h.1.val h.2.val = _
  rw [wickHistory_channel_scale_slots d h A B C]
  dsimp only [A, B]
  simp only [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← mul_inv,
    ← pow_add, u, jetWordOrder]
  rfl

/-- The total per-slot factor is one radius factor for each distinct
slope address times the full contracted jet weight. -/
theorem wickSineAxis_jetFactor_product {r q n : ℕ}
    {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (R s : ℝ) (l m : Fin q → JetLeg) :
    let a i := wickSineAxis L (Fin.castAdd n (Fin.castAdd q i))
    let b j := wickSineAxis L (Fin.castAdd n (Fin.natAdd q j))
    ((∏ i, (a i).elim 1 (fun _ => R) * s ^ (l i).2.order) *
      ∏ j, (b j).elim 1 (fun _ => R) * s ^ (m j).2.order) =
        (∏ i, (L i).elim 1 (fun _ => R)) * s ^ (jetWordOrder l + jetWordOrder m) := by
  intro a b
  have h := wickSineAxis_power_product L R
  change ((∏ i, (a i).elim 1 (fun _ => R)) * ∏ j, (b j).elim 1 (fun _ => R)) =
    (∏ i, (L i).elim 1 (fun _ => R)) at h
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, jetWordOrder]
  rw [mul_mul_mul_comm, h]

/-- The jet normalization is the same on every term of a displacement
fibre. The complete labels determine it even when the positions move. -/
theorem wickHistory_sum_spatialSineFibre_jetPairing
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : (i : Fin (r + 1)) →
      {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (wickSinePivot L pivot i)).2 = 0} //
        wickSineRelativeCenter (L i) y.val})
    (x : {x : Fin (r + 1) → Pt // x root = 0})
    (α : Fin (q + q + n) → JetLeg) (s : ℝ)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (Fin (q + q + n) → JetLeg × Pt) → ℂ)
    (hα : (fun j => (((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt)
      d root (wickSinePivot L pivot)).symm ((fun i => (y i).val), x)).val j).1) = α) :
    let C₁ (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let C₂ (j : Fin q) := Fin.castAdd n (Fin.natAdd q j)
    let u := jetWordOrder (α ∘ C₁) + jetWordOrder (α ∘ C₂)
    let z (b : (i : Fin (r + 1)) → wickSineChoice (L i)) :=
      ((wickSineSpatialSupportEquiv L root pivot).symm (y, b, x)).val.val
    let F (g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) :=
      ∑ b, K (z b) * renormalizedVertexBBFChannel d
        (fun i j => g' (z b (C₁ i)) (z b (C₂ j))) h.1.val h.2.val
    F (jetKernelOneStepJetPairing s g) = ((s : ℂ) ^ u)⁻¹ * F g := by
  intro C₁ C₂ u z F
  dsimp only [F]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hb (i : Fin (q + q + n)) : (z b i).1 = α i := by
    dsimp only [z]
    rw [wickSineSpatialSupportEquiv_symm_sites L root pivot y b x]
    exact congrFun hα i
  have he₁ (i : Fin q) : z b (C₁ i) = (α (C₁ i), (z b (C₁ i)).2) :=
    Prod.ext (hb _) rfl
  have he₂ (j : Fin q) : z b (C₂ j) = (α (C₂ j), (z b (C₂ j)).2) :=
    Prod.ext (hb _) rfl
  let l : Fin q → JetLeg := α ∘ C₁
  let m : Fin q → JetLeg := α ∘ C₂
  have hjet := wickHistory_channel_jetPairing_of_labels d h g s l m
    (fun i => (z b (C₁ i)).2) (fun j => (z b (C₂ j)).2)
  have hjet' :
      renormalizedVertexBBFChannel d
        (fun i j => jetKernelOneStepJetPairing s g (z b (C₁ i)) (z b (C₂ j))) h.1.val h.2.val =
      ((s : ℂ) ^ u)⁻¹ * renormalizedVertexBBFChannel d
        (fun i j => g (z b (C₁ i)) (z b (C₂ j))) h.1.val h.2.val := by
    have eqJet : (fun i j => jetKernelOneStepJetPairing s g (z b (C₁ i)) (z b (C₂ j))) =
        fun i j => jetKernelOneStepJetPairing s g (l i, (z b (C₁ i)).2) (m j, (z b (C₂ j)).2) :=
      funext fun i => funext fun j => congrArg₂ (jetKernelOneStepJetPairing s g) (he₁ i) (he₂ j)
    have eqRaw : (fun i j => g (z b (C₁ i)) (z b (C₂ j))) =
        fun i j => g (l i, (z b (C₁ i)).2) (m j, (z b (C₂ j)).2) :=
      funext fun i => funext fun j => congrArg₂ g (he₁ i) (he₂ j)
    rw [eqJet, eqRaw]
    exact hjet
  rw [hjet']
  ring

end TiltedIsing.Impl.RG.Packet3

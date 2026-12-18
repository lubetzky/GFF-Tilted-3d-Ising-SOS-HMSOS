-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainDatum
import Mathlib.Tactic

/-! # A physical correction cut covering the two-compensator label group -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- A finite enlargement includes every branch datum of the two-link
group and every complete internal assignment obtained by ordering its
fixed four contracted physical occurrences. This includes the native
orders in both colours and allows coinciding physical sites. -/
theorem physicalT3_whiteTwoCompensator_cutCover
    (F : PhysicalT3PlanePrefixCutoff) (full : Fin 8 → JetLeg × Pt)
    (hB : ∀ j : Fin 8, j.val < 2 → (full j).1.1.val % 2 = 0)
    (hW : ∀ j : Fin 8, 2 ≤ j.val → j.val < 4 → (full j).1.1.val % 2 ≠ 0) :
    let D (k : WhiteTwoCompensatorOrder) :=
      physicalT3WhiteTwoCompensatorDatum k (Prod.fst ∘ full) hB hW
    let d (k : WhiteTwoCompensatorOrder) := (D k).val
    ∃ G : PhysicalT3PlanePrefixCutoff,
      F.correction.branch ⊆ G.correction.branch ∧
      (∀ q, F.correction.internal q ⊆ G.correction.internal q) ∧
      (∀ k, (⟨1,d k⟩ : Σ j : ℕ, JetKernelOneStepColorDatum (j+2)) ∈ G.correction.branch) ∧
      (∀ k (e : Fin ((d k).pairs+(d k).pairs+(d k).external) ≃ Fin 8),
        (∀ i : Fin ((d k).pairs+(d k).pairs), (e (Fin.castAdd (d k).external i)).val < 4) →
        (fun i => full (e (Fin.castAdd (d k).external i))) ∈ G.correction.internal (d k).pairs) := by
  intro D d
  let index (k : WhiteTwoCompensatorOrder) : Σ j : ℕ, JetKernelOneStepColorDatum (j+2) := ⟨1,d k⟩
  let branch := Finset.univ.image index
  let lift (q : ℕ) (hq : q = 2) (σ : Fin 4 → Fin 4) (i : Fin (q+q)) :=
    full (Fin.castAdd 4 (σ (Fin.cast (by omega : q+q = 4) i)))
  let internal (q : ℕ) : Finset (Fin (q+q) → JetLeg × Pt) :=
    if hq : q = 2 then Finset.univ.image (lift q hq) else ∅
  let old := F.correction
  let B : PhysicalT3PlaneShellCutoff :=
    { old with branch := old.branch ∪ branch, internal := fun q => old.internal q ∪ internal q }
  let G : PhysicalT3PlanePrefixCutoff := { F with correction := B }
  refine ⟨G, Finset.subset_union_left, fun _ => Finset.subset_union_left, ?_, ?_⟩
  · intro k
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  · intro k e he
    apply Finset.mem_union_right
    change (fun i => full (e (Fin.castAdd (d k).external i))) ∈ internal (d k).pairs
    have hq : (d k).pairs = 2 := (D k).property.1
    simp only [internal, dite_eq_left hq]
    let uncast : Fin 4 → Fin ((d k).pairs+(d k).pairs) := Fin.cast (by omega)
    let σ (i : Fin 4) : Fin 4 :=
      ⟨(e (Fin.castAdd (d k).external (uncast i))).val, he (uncast i)⟩
    refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, ?_⟩
    funext i
    exact congrArg full (Fin.ext (by rfl))

end TiltedIsing.Impl.RG.Packet3

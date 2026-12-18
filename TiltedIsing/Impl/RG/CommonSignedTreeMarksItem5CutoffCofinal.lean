-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffLimit

/-! # Cofinality of the component windows on the common cutoff -/

public section

open Filter

namespace TiltedIsing.Impl.RG.Packet3.Item5Cutoff

private theorem tendsto_window {ι : Type} (W : Item5Cutoff → Finset ι)
    (hmono : ∀ F G, F.Included G → W F ⊆ W G)
    (hseed : ∀ S, ∃ F, S ⊆ W F) :
    Tendsto W exhaustion atTop := by
  refine tendsto_atTop.2 fun S => ?_
  obtain ⟨F, hF⟩ := hseed S
  have hEv : ∀ᶠ G in exhaustion, F.Included G :=
    (iInf_le (fun F : Item5Cutoff => 𝓟 {G | F.Included G}) F) (mem_principal_self _)
  exact hEv.mono fun G hFG => hF.trans (hmono F G hFG)

/-- At a given shell the source sampler window eventually contains every
finite set of Taylor rows. -/
theorem tendsto_sourceTrim (j : ℕ) :
    Tendsto (fun F : Item5Cutoff => F.1.sourceTrim j) exhaustion atTop := by
  refine tendsto_window _ (fun _ _ h => h.2.2.1 j) fun S => ?_
  exact ⟨⟨{ empty.1 with sourceTrim := fun _ => S }, ∅⟩, Finset.Subset.rfl⟩

/-- The source-bilinear observation eventually includes every finite
set of exterior positions. -/
theorem tendsto_probe :
    Tendsto (fun F : Item5Cutoff => F.2) exhaustion atTop :=
  tendsto_window _ (fun _ _ h => h.2.2.2) fun S =>
    ⟨⟨empty.1, S⟩, Finset.Subset.rfl⟩

/-- The canonical unary colours exhaust every finite subset at the
fixed retained degree. -/
theorem tendsto_self (j n : ℕ) :
    Tendsto (fun F : Item5Cutoff => (F.1.lattice j).self n) exhaustion atTop := by
  refine tendsto_window _ (fun _ _ h => (h.1 j).1 n) fun S => ?_
  let W (k : ℕ) : Finset {d : JetKernelOneStepCanonicalSelfIndex // d.datum.external = k} :=
    if h : k = n then h.symm ▸ S else ∅
  refine ⟨⟨{ empty.1 with lattice := fun i => { empty.1.lattice i with self := W } }, ∅⟩, ?_⟩
  change S ⊆ W n
  simpa only [W, dite_eq_left rfl] using (Finset.Subset.rfl : S ⊆ S)

/-- The branching colours exhaust all finite arity and degree selections
at the fixed retained degree. -/
theorem tendsto_branch (j n : ℕ) :
    Tendsto (fun F : Item5Cutoff => (F.1.lattice j).branch n) exhaustion atTop := by
  refine tendsto_window _ (fun _ _ h => (h.1 j).2.1 n) fun S => ?_
  let W (k : ℕ) : Finset (Σ s : ℕ, {d : JetKernelOneStepColorDatum (s + 2) // d.external = k}) :=
    if h : k = n then h.symm ▸ S else ∅
  refine ⟨⟨{ empty.1 with lattice := fun i => { empty.1.lattice i with branch := W } }, ∅⟩, ?_⟩
  change S ⊆ W n
  simpa only [W, dite_eq_left rfl] using (Finset.Subset.rfl : S ⊆ S)

/-- The vacuum colours exhaust every finite selection independently of
the retained field degrees. -/
theorem tendsto_vacuum (j : ℕ) :
    Tendsto (fun F : Item5Cutoff => (F.1.lattice j).vacuum) exhaustion atTop :=
  tendsto_window _ (fun _ _ h => (h.1 j).2.2.1) fun S =>
    ⟨⟨{ empty.1 with lattice := fun i => { empty.1.lattice i with vacuum := S } }, ∅⟩,
      Finset.Subset.rfl⟩

/-- The complete Wick center windows at a fixed shell and pair count
exhaust all finite center sets. -/
theorem tendsto_centers (j q : ℕ) :
    Tendsto (fun F : Item5Cutoff => (F.1.lattice j).internal q) exhaustion atTop := by
  refine tendsto_window _ (fun _ _ h => (h.1 j).2.2.2 q) fun S => ?_
  let W (k : ℕ) : Finset (Fin (k + k) → JetLeg × Pt) :=
    if h : k = q then h.symm ▸ S else ∅
  refine ⟨⟨{ empty.1 with lattice := fun i => { empty.1.lattice i with internal := W } }, ∅⟩, ?_⟩
  change S ⊆ W q
  simpa only [W, dite_eq_left rfl] using (Finset.Subset.rfl : S ⊆ S)

/-- At a retained field, the translated complete center window is
cofinal as well. A single retained site suffices to include any finite
set of desired centers. -/
theorem tendsto_centers_at (j q : ℕ) {n : ℕ} (x : Fin n → Pt) (i : Fin n) :
    Tendsto (fun F : Item5Cutoff => (F.1.lattice j).internalAt x q) exhaustion atTop := by
  classical
  refine tendsto_atTop.2 fun S => ?_
  let shift (z : Fin (q + q) → JetLeg × Pt) (k : Fin (q + q)) :=
    ((z k).1, (z k).2 - x i)
  have hSeed := tendsto_atTop.mp (tendsto_centers j q) (S.image shift)
  filter_upwards [hSeed] with F hF
  intro z hz
  unfold LatticeWindow.internalAt
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
  refine Finset.mem_image.mpr ⟨shift z, hF (Finset.mem_image_of_mem shift hz), ?_⟩
  funext k
  simp only [shift, sub_add_cancel, Prod.mk.eta]

/-- A finite seed in the ordinary window is exhausted together with
its entire anchored permutation orbit. -/
theorem tendsto_ordinary (j n : ℕ) :
    Tendsto (fun F : Item5Cutoff => F.1.ordinary j n) exhaustion atTop := by
  refine tendsto_window _ (fun _ _ h => h.2.1 j n) fun S => ?_
  let P (k : ℕ) : Finset (RGAnchoredPositionTuple k) :=
    if h : k = n then h.symm ▸ S else ∅
  let F : Item5JointWindow :=
    { empty.1 with
      ordinary := fun _ => planeWindowClosure P
      ordinary_closed := fun _ => (planeWindowClosure_spec P).2 }
  refine ⟨⟨F, ∅⟩, ?_⟩
  change S ⊆ planeWindowClosure P n
  simpa only [P, dite_eq_left rfl] using (planeWindowClosure_spec P).1 n

end TiltedIsing.Impl.RG.Packet3.Item5Cutoff

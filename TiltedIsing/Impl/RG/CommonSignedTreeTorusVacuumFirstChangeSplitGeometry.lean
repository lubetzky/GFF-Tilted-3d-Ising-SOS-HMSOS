-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBulkJetCorrection
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkIndex
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-! # The length cutoff for the regular first-shell vacuum trees -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private theorem vacuumPeriod_ne_zero (T : RGTorusShape) :
    ∃ p : rgPeriodLattice T.basis, p ≠ 0 := by
  let B := T.basis
  let p : rgPeriodLattice B :=
    ⟨(B.a, B.c), AddSubgroup.subset_closure ⟨0, by simp⟩⟩
  refine ⟨p, ?_⟩
  intro h
  have h₁ : B.a = 0 := congrArg (fun q : rgPeriodLattice B => q.val.1) h
  have h₂ : B.c = 0 := congrArg (fun q : rgPeriodLattice B => q.val.2) h
  simpa [h₁, h₂] using B.right₁₁

private theorem vacuumPeriod_hasRadius (T : RGTorusShape) :
    ∃ n, ∃ p : rgPeriodLattice T.basis, p ≠ 0 ∧ infraredLatticeRadiusSq p.val = n := by
  obtain ⟨p, hp⟩ := vacuumPeriod_ne_zero T
  exact ⟨_, p, hp, rfl⟩

/-- The shortest nonzero Euclidean period, in lattice units. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
noncomputable def vacuumTreeSystole (T : RGTorusShape) : ℝ :=
  Real.sqrt (Nat.find (vacuumPeriod_hasRadius T) : ℝ)

/-- The length cutoff uses the attained systole of the actual torus. -/
theorem vacuumTreeSystole_spec (T : RGTorusShape) :
    (∃ p : rgPeriodLattice T.basis, p ≠ 0 ∧
      vacuumTreeSystole T = momentumNorm (rgIntegerDisplacement p.val)) ∧
    ∀ p : rgPeriodLattice T.basis, p ≠ 0 →
      vacuumTreeSystole T ≤ momentumNorm (rgIntegerDisplacement p.val) := by
  obtain ⟨p, hp, hr⟩ := Nat.find_spec (vacuumPeriod_hasRadius T)
  constructor
  · refine ⟨p, hp, ?_⟩
    rw [vacuumTreeSystole, ← hr, infraredLatticeRadiusSq_cast]
    rfl
  · intro q hq
    have hn := Nat.find_min' (vacuumPeriod_hasRadius T) ⟨q, hq, rfl⟩
    unfold vacuumTreeSystole
    apply Real.sqrt_le_sqrt
    have hn' : (Nat.find (vacuumPeriod_hasRadius T) : ℝ) ≤ infraredLatticeRadiusSq q.val := by
      exact_mod_cast hn
    simpa only [infraredLatticeRadiusSq_cast, rgIntegerDisplacement] using hn'

/-- Translate an oriented plane displacement to a shortest representative
of the same torus displacement. -/
@[expose] noncomputable def vacuumTreeShortestShift (Γ : AddSubgroup HexCoord) (x : HexCoord) : Γ :=
  let y := finiteVolumeJetShortestLift Γ (x : HexCoord ⧸ Γ)
  ⟨y - x, QuotientAddGroup.eq_iff_sub_mem.mp (infraredTorus_minimal_lift Γ _).choose_spec.1⟩

theorem vacuumTreeShortestShift_length_le (Γ : AddSubgroup HexCoord) (x : HexCoord) (p : Γ) :
    momentumNorm (rgIntegerDisplacement (x + (vacuumTreeShortestShift Γ x).val)) ≤
      momentumNorm (rgIntegerDisplacement (x + p.val)) := by
  let y := finiteVolumeJetShortestLift Γ (x : HexCoord ⧸ Γ)
  have hy : x + (vacuumTreeShortestShift Γ x).val = y := by
    change x + (y - x) = y
    abel
  rw [hy]
  exact (infraredTorus_minimal_lift Γ (x : HexCoord ⧸ Γ)).choose_spec.2 (x + p.val)
    (QuotientAddGroup.eq_iff_sub_mem.mpr (by simp))

theorem vacuumTreeShortestShift_eq_of_short (T : RGTorusShape) (x : HexCoord)
    (p : rgPeriodLattice T.basis)
    (h : 2 * momentumNorm (rgIntegerDisplacement (x + p.val)) < vacuumTreeSystole T) :
    vacuumTreeShortestShift (rgPeriodLattice T.basis) x = p := by
  have he : ((x + p.val : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) = x :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (by simp)
  have hl := finiteVolumeJetShortestLift_eq_of_short (rgPeriodLattice T.basis)
    (vacuumTreeSystole T) (vacuumTreeSystole_spec T).2 (x + p.val) h
  rw [he] at hl
  apply Subtype.ext
  change finiteVolumeJetShortestLift (rgPeriodLattice T.basis) (x : HexCoord ⧸ rgPeriodLattice T.basis) - x = p.val
  rw [hl]
  abel

private theorem vacuumInput_support_connected (P : TorusFirstTreesPlanarInput) :
    (honeycomb.induce (P.support : Set HexVertex)).Connected := by
  classical
  rcases P with P | ⟨⟨a,b⟩,h,hcol⟩
  · change (honeycomb.induce (rgPlanarPatternSupportFinset P : Set HexVertex)).Connected
    rw [rgPlanarPatternSupportFinset_coe]
    exact P.2.2.2
  · change (honeycomb.induce (↑({a,b} : Finset HexVertex) : Set HexVertex)).Connected
    have ha : a ∈ ({a,b} : Finset HexVertex) := by simp
    have hb : b ∈ ({a,b} : Finset HexVertex) := by simp
    refine { nonempty := ⟨⟨a,ha⟩⟩, preconnected := ?_ }
    intro x y
    have hx : x.val = a ∨ x.val = b := by simpa using x.property
    have hy : y.val = a ∨ y.val = b := by simpa using y.property
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (Subtype.ext (hx.trans hy.symm)) ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (show honeycomb.Adj x.val y.val by simpa [hx,hy] using h)
    · exact SimpleGraph.Adj.reachable (show honeycomb.Adj x.val y.val by simpa [hx,hy] using h.symm)
    · exact (Subtype.ext (hx.trans hy.symm)) ▸ SimpleGraph.Reachable.rfl

/-- A spanning tree fixed on each original honeycomb support, including
the sites of all incident sources. The choice specification gives
containment in the induced honeycomb graph and `IsTree`. A translated
endpoint can carry the transport of this tree. Choosing a tree on the
translated support is a separate construction. -/
noncomputable def vacuumInputConnectingTree (P : TorusFirstTreesPlanarInput) :
    SimpleGraph ↥(P.support : Set HexVertex) :=
  (vacuumInput_support_connected P).exists_isTree_le.choose

theorem vacuumInputConnectingTree_spec (P : TorusFirstTreesPlanarInput) :
    vacuumInputConnectingTree P ≤ honeycomb.induce (P.support : Set HexVertex) ∧
    (vacuumInputConnectingTree P).IsTree :=
  (vacuumInput_support_connected P).exists_isTree_le.choose_spec

/-- The sum of the actual Euclidean edge lengths of the internal tree. -/
@[expose] noncomputable def vacuumInputConnectingLength (P : TorusFirstTreesPlanarInput) : ℝ :=
  let G := vacuumInputConnectingTree P
  ∑ e ∈ G.edgeFinset, e.lift ⟨fun x y =>
    momentumNorm (rgIntegerDisplacement (x.val.1 - y.val.1)), by
      intro x y
      simp only [rgIntegerDisplacement, momentumNorm, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
      congr 1
      ring⟩

theorem vacuumInputConnectingLength_nonneg (P : TorusFirstTreesPlanarInput) :
    0 ≤ vacuumInputConnectingLength P := by
  unfold vacuumInputConnectingLength
  apply Finset.sum_nonneg
  intro e _
  induction e using Sym2.inductionOn
  exact momentumNorm_nonneg _

end TiltedIsing.Impl.RG.Packet3


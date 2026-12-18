-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelTransport
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointStatement
public import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! # A fixed finite tiling-patch kernel for the HMSOS radius cutoff -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos TiltedIsing.Impl.RG
open scoped Classical ENNReal
noncomputable section

/-- Honeycomb graph balls of finite radius contain finitely many triangles. -/
theorem hmsosHoneycomb_finite_ball (o : HexVertex) (r : ℕ) :
    (honeycomb.ball o (r : ℕ∞)).Finite := by
  induction r generalizing o with
  | zero => simp
  | succ r ih =>
    let V := {o} ∪ ⋃ v ∈ honeycomb.neighborSet o, honeycomb.ball v (r : ℕ∞)
    have hV : V.Finite := (Set.finite_singleton o).union
      ((honeycomb.neighborSet o).toFinite.biUnion fun v _ => ih v)
    apply hV.subset
    intro v hv
    have hdist : honeycomb.edist o v < ((r + 1 : ℕ) : ℕ∞) := by
      simpa only [SimpleGraph.mem_ball, SimpleGraph.edist_comm] using hv
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_of_lt (hdist.trans_le le_top))
    have hlen : p.length < r + 1 := by exact_mod_cast hp.trans_lt hdist
    cases p with
    | nil => exact Or.inl rfl
    | cons h q =>
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨_, h, ?_⟩)
      rw [SimpleGraph.mem_ball, SimpleGraph.edist_comm]
      have hq : q.length < r := by
        rw [SimpleGraph.Walk.length_cons] at hlen
        omega
      exact q.edist_le.trans_lt (by exact_mod_cast hq)

private theorem tile_endpoint_mem_nextBall (o : HexVertex) (r : ℕ)
    {u v : HexVertex} (hu : u ∈ honeycomb.ball o (r : ℕ∞)) (h : honeycomb.Adj u v) :
    v ∈ honeycomb.ball o ((r + 1 : ℕ) : ℕ∞) := by
  have hvu : honeycomb.edist v u ≤ 1 :=
    SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl h.symm)
  rw [SimpleGraph.mem_ball] at hu ⊢
  calc
    honeycomb.edist v o ≤ honeycomb.edist v u + honeycomb.edist u o :=
      SimpleGraph.edist_triangle
    _ ≤ honeycomb.edist u o + 1 := by
      simpa only [add_comm (honeycomb.edist v u)] using
        add_le_add_right hvu (honeycomb.edist u o)
    _ < _ := by
      rw [Nat.cast_add, Nat.cast_one]
      exact (ENat.add_lt_add_iff_right (by simp)).2 hu

/-- Read the tiling in sorting-diagonal coordinates on the finite ball
with room for the mates of all queried triangles. -/
def hmsosRadiusPatchEdges (o : HexVertex) (r : ℕ) : Finset (HexVertex × HexVertex) :=
  let U := (hmsosHoneycomb_finite_ball o (r + 2)).toFinset
  U ×ˢ U

private theorem hmsosRadiusPatchEdges_mem (o : HexVertex) (r : ℕ)
    (t : HexVertex × HexVertex) (ht : honeycomb.Adj t.1 t.2)
    (h : t.1 ∈ honeycomb.ball o ((r + 1 : ℕ) : ℕ∞) ∨
      t.2 ∈ honeycomb.ball o ((r + 1 : ℕ) : ℕ∞)) :
    t ∈ hmsosRadiusPatchEdges o r := by
  have hm : honeycomb.ball o ((r + 1 : ℕ) : ℕ∞) ⊆
      honeycomb.ball o ((r + 2 : ℕ) : ℕ∞) :=
    honeycomb.ball_mono (by exact_mod_cast (show r + 1 ≤ r + 2 by omega))
  unfold hmsosRadiusPatchEdges
  rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  exact h.elim (fun h => ⟨hm h, tile_endpoint_mem_nextBall o (r + 1) h ht⟩)
    (fun h => ⟨tile_endpoint_mem_nextBall o (r + 1) h ht.symm, hm h⟩)

/-- The radius patch records precisely presence of each oriented edge
in the finite edge set. It depends only on the tiling. -/
def hmsosRadiusPatch (φ : PlanarFootprintReference) (o : HexVertex) (r : ℕ) :
    hmsosRadiusPatchEdges o r → Bool :=
  fun t => decide (t.val ∈ φ.tiling)

private theorem closure_connected
    (φ : PlanarFootprintReference) (o : HexVertex) (r : ℕ)
    (P : Finset (HexVertex × HexVertex))
    (hP : ∀ t, t ∈ P ↔ t ∈ φ.tiling ∧
      (t.1 ∈ honeycomb.ball o ((r + 1 : ℕ) : ℕ∞) ∨
        t.2 ∈ honeycomb.ball o ((r + 1 : ℕ) : ℕ∞))) :
    (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected := by
  let V := honeycomb.ball o ((r + 1 : ℕ) : ℕ∞)
  let U : Set HexVertex := triangleSupport P
  have hm := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  have hVU : V ⊆ U := by
    intro v hv
    obtain ⟨t, ⟨ht, hvt⟩, _⟩ := hm.2 v
    exact (mem_triangleSupport_iff P v).mpr
      ⟨t, (hP t).mpr ⟨ht, hvt.elim (fun h => Or.inl (h ▸ hv)) (fun h => Or.inr (h ▸ hv))⟩,
        hvt⟩
  have ho : o ∈ U := hVU (SimpleGraph.mem_ball_self (by exact_mod_cast Nat.succ_pos r))
  have reachable (a : HexVertex) (ha : a ∈ V) :
      (honeycomb.induce U).Reachable ⟨o, ho⟩ ⟨a, hVU ha⟩ := by
    have hd : honeycomb.edist o a < ((r + 1 : ℕ) : ℕ∞) := by
      simpa only [V, SimpleGraph.mem_ball, SimpleGraph.edist_comm] using ha
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_of_lt (hd.trans_le le_top))
    refine ⟨p.induce U (fun x hx => hVU ?_)⟩
    change honeycomb.edist x o < ((r + 1 : ℕ) : ℕ∞)
    rw [SimpleGraph.edist_comm]
    exact (p.takeUntil x hx).edist_le.trans_lt
      ((by exact_mod_cast p.length_takeUntil_le_length hx :
        ((p.takeUntil x hx).length : ℕ∞) ≤ p.length).trans_lt (hp.trans_lt hd))
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨o, ho⟩, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨t, ht, hvt⟩ := (mem_triangleSupport_iff P v).mp hv
  obtain ⟨hφ, he⟩ := (hP t).mp ht
  rcases he with he | he
  · rcases hvt with rfl | rfl
    · exact reachable _ he
    · exact (reachable _ he).trans (SimpleGraph.Adj.reachable (G := honeycomb.induce U)
        (SimpleGraph.induce_adj.mpr (hm.1 _ hφ)))
  · rcases hvt with rfl | rfl
    · exact (reachable _ he).trans (SimpleGraph.Adj.reachable (G := honeycomb.induce U)
        (SimpleGraph.induce_adj.mpr (hm.1 _ hφ).symm))
    · exact reachable _ he

/-- Reindexing by a finite tiling patch preserves the entire family of
window observations and the unnormalized Boltzmann weights. -/
theorem hmsosPlanarRadiusGas_equiv_of_radiusPatch
    (β : ℝ) (φ ψ : PlanarFootprintReference) (o : HexVertex) (r : ℕ)
    (he : hmsosRadiusPatch φ o r = hmsosRadiusPatch ψ o r) :
    ∃ e : HmsosPlanarRadiusGasState φ o r ≃ HmsosPlanarRadiusGasState ψ o r,
      (∀ F, hmsosPlanarRadiusGasWeight β φ o r F = hmsosPlanarRadiusGasWeight β ψ o r (e F)) ∧
      ∀ A F, hmsosPlanarRadiusGasObservation φ o r A F =
        hmsosPlanarRadiusGasObservation ψ o r A (e F) := by
  let V := honeycomb.ball o ((r + 1 : ℕ) : ℕ∞)
  let P := (hmsosRadiusPatchEdges o r).filter (fun t => t ∈ φ.tiling ∧ (t.1 ∈ V ∨ t.2 ∈ V))
  have hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2.1
  have hψ := (monotoneSurface_isPerfectMatching ψ.spin ψ.monotone ψ.ends).2.1
  have hP (t) : t ∈ P ↔ t ∈ φ.tiling ∧ (t.1 ∈ V ∨ t.2 ∈ V) := by
    rw [Finset.mem_filter]
    exact ⟨And.right, fun ⟨ht, hv⟩ =>
      ⟨hmsosRadiusPatchEdges_mem o r t (hφ t ht) hv, ht, hv⟩⟩
  have agree (t) (ht : t ∈ hmsosRadiusPatchEdges o r) : t ∈ φ.tiling ↔ t ∈ ψ.tiling :=
    decide_eq_decide.mp (congrFun he ⟨t, ht⟩)
  have hmono : honeycomb.ball o (r : ℕ∞) ⊆ V :=
    honeycomb.ball_mono (by exact_mod_cast Nat.le_succ r)
  apply hmsosPlanarRadiusGas_equiv_of_commonTilePatch β φ ψ o r P
  · exact fun t ht => ((hP t).mp ht).1
  · exact fun t ht => (agree t (Finset.mem_filter.mp ht).1).mp ((hP t).mp ht).1
  · exact closure_connected φ o r P hP
  · intro t ht hv _
    refine (hP t).mpr ⟨?_, Or.inl (hmono hv)⟩
    rcases ht with ht | ht
    · exact ht
    · exact (agree t (hmsosRadiusPatchEdges_mem o r t (hψ t ht) (Or.inl (hmono hv)))).mpr ht

/-- The planar restricted kernel is determined by its finite tiling patch. -/
theorem hmsosPlanarRadiusKernel_eq_of_radiusPatch
    (β : ℝ) (φ ψ : PlanarFootprintReference) (A : Finset HexVertex) (o : HexVertex) (r : ℕ)
    (he : hmsosRadiusPatch φ o r = hmsosRadiusPatch ψ o r) :
    hmsosPlanarRadiusKernel β φ A o r = hmsosPlanarRadiusKernel β ψ A o r := by
  obtain ⟨e, hweight, hread⟩ := hmsosPlanarRadiusGas_equiv_of_radiusPatch β φ ψ o r he
  unfold hmsosPlanarRadiusKernel
  have hZ : (∑' F, hmsosPlanarRadiusGasWeight β φ o r F) =
      ∑' F, hmsosPlanarRadiusGasWeight β ψ o r F := by
    simp_rw [hweight]
    exact e.tsum_eq (hmsosPlanarRadiusGasWeight β ψ o r)
  rw [hZ]
  congr 1
  ext E hE
  simp only [Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul, hweight, hread A]
  exact e.tsum_eq (fun F => hmsosPlanarRadiusGasWeight β ψ o r F *
    Measure.dirac (hmsosPlanarRadiusGasObservation ψ o r A F) E)

/-- One Markov kernel works for all volumes and planar references
realizing a given patch, once the actual radius law is a probability.
Unrealized patch values can be assigned the empty list. -/
def hmsosFiniteTilingPatchKernel [MeasurableSpace Bool] [DiscreteMeasurableSpace Bool]
    (β : ℝ) (A : Finset HexVertex) (o : HexVertex) (r : ℕ) :
    Kernel (hmsosRadiusPatchEdges o r → Bool) HmsosPlanarCommonList :=
  Kernel.ofFunOfCountable fun p =>
    if h : ∃ φ, hmsosRadiusPatch φ o r = p ∧
        IsProbabilityMeasure (hmsosPlanarRadiusKernel β φ A o r)
    then hmsosPlanarRadiusKernel β h.choose A o r
    else Measure.dirac (Quotient.mk _ ∅)

instance hmsosFiniteTilingPatchKernel_markov [MeasurableSpace Bool] [DiscreteMeasurableSpace Bool]
    (β : ℝ) (A : Finset HexVertex) (o : HexVertex) (r : ℕ) :
    IsMarkovKernel (hmsosFiniteTilingPatchKernel β A o r) := by
  constructor
  intro p
  unfold hmsosFiniteTilingPatchKernel Kernel.ofFunOfCountable
  change IsProbabilityMeasure (if h : ∃ φ, hmsosRadiusPatch φ o r = p ∧
    IsProbabilityMeasure (hmsosPlanarRadiusKernel β φ A o r)
    then hmsosPlanarRadiusKernel β h.choose A o r else Measure.dirac (Quotient.mk _ ∅))
  split_ifs with h
  · exact h.choose_spec.2
  · infer_instance

/-- Evaluation at a realized tiling patch gives the native radius
kernel for that reference, regardless of which realization was chosen. -/
theorem hmsosFiniteTilingPatchKernel_eq [MeasurableSpace Bool] [DiscreteMeasurableSpace Bool]
    (β : ℝ) (φ : PlanarFootprintReference) (A : Finset HexVertex) (o : HexVertex) (r : ℕ)
    (hφ : IsProbabilityMeasure (hmsosPlanarRadiusKernel β φ A o r)) :
    hmsosFiniteTilingPatchKernel β A o r (hmsosRadiusPatch φ o r) =
      hmsosPlanarRadiusKernel β φ A o r := by
  have h : ∃ ψ, hmsosRadiusPatch ψ o r = hmsosRadiusPatch φ o r ∧
    IsProbabilityMeasure (hmsosPlanarRadiusKernel β ψ A o r) := ⟨φ, rfl, hφ⟩
  change (if h : ∃ ψ, hmsosRadiusPatch ψ o r = hmsosRadiusPatch φ o r ∧
      IsProbabilityMeasure (hmsosPlanarRadiusKernel β ψ A o r)
    then hmsosPlanarRadiusKernel β h.choose A o r else Measure.dirac (Quotient.mk _ ∅)) = _
  rw [dite_eq_left h]
  exact hmsosPlanarRadiusKernel_eq_of_radiusPatch β _ φ A o r h.choose_spec.1

/-- Every periodic pullback identified by the plane/torus statement
is obtained by evaluating the same finite patch kernel. The period
indices do not occur in the domain or codomain of the kernel. -/
theorem hmsosFiniteTilingPatchKernel_periodic_eq
    [MeasurableSpace Bool] [DiscreteMeasurableSpace Bool]
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : Finset HexVertex) (o : HexVertex) (r : ℕ) (S : Finset Square)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (hident : hmsosPlanarRadiusKernel β (periodicSortingPlanarReference φ) A o r =
      hmsosPulledBackPeriodicRadiusKernel β φ A o r S hβ) :
    hmsosFiniteTilingPatchKernel β A o r
      (hmsosRadiusPatch (periodicSortingPlanarReference φ) o r) =
      hmsosPulledBackPeriodicRadiusKernel β φ A o r S hβ := by
  refine (hmsosFiniteTilingPatchKernel_eq β _ A o r ?_).trans hident
  rw [hident]
  unfold hmsosPulledBackPeriodicRadiusKernel
  infer_instance

/-- The same finite tiling patch indexed in the physical diagonal
coordinates of the common joint carrier. -/
def hmsosRawRadiusPatchEdges (o : HexVertex) (r : ℕ) : Finset (HexVertex × HexVertex) :=
  (hmsosRadiusPatchEdges o r).image (fun e => (hmsosSortHex e.1, hmsosSortHex e.2))

/-- Pull the common edge-field patch into the sorting coordinates
used by the literal planar radius kernel. -/
def hmsosReadRawRadiusPatch (o : HexVertex) (r : ℕ)
    (p : hmsosRawRadiusPatchEdges o r → Bool) : hmsosRadiusPatchEdges o r → Bool :=
  fun e => p ⟨(hmsosSortHex e.val.1, hmsosSortHex e.val.2),
    Finset.mem_image_of_mem _ e.property⟩

/-- The finite coordinate readout agrees with the actual reference
tiling restricted to the corresponding sorting-coordinate patch. -/
theorem hmsosReadRawRadiusPatch_eq (φ : PlanarFootprintReference)
    (o : HexVertex) (r : ℕ) (x : (HexVertex × HexVertex) → Bool)
    (hx : ∀ e, x e = decide ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ φ.tiling)) :
    hmsosReadRawRadiusPatch o r ((hmsosRawRadiusPatchEdges o r).restrict x) =
      hmsosRadiusPatch φ o r := by
  have h (u : HexVertex) : hmsosUnsortHex (hmsosSortHex u) = u := by
    rcases u with ⟨⟨a,b⟩,c⟩
    cases c <;> ext <;> simp [hmsosUnsortHex, hmsosSortHex] <;> omega
  funext e
  change x (hmsosSortHex e.val.1, hmsosSortHex e.val.2) = decide (e.val ∈ φ.tiling)
  rw [hx]
  simp only [h, Prod.eta]

/-- A period-independent cutoff kernel directly on finite cylinders of
the common diagonal carrier. The cutoff values are in the planar branch. -/
def hmsosRawFiniteTilingPatchKernel [MeasurableSpace Bool] [DiscreteMeasurableSpace Bool]
    (β : ℝ) (A : Finset HexVertex) (o : HexVertex) (r : ℕ) :
    Kernel (hmsosRawRadiusPatchEdges o r → Bool) HmsosCommonMarkedList :=
  ((hmsosFiniteTilingPatchKernel β A o r).comap (hmsosReadRawRadiusPatch o r)
    (measurable_of_countable _)).map Sum.inl

instance hmsosRawFiniteTilingPatchKernel_markov
    [MeasurableSpace Bool] [DiscreteMeasurableSpace Bool]
    (β : ℝ) (A : Finset HexVertex) (o : HexVertex) (r : ℕ) :
    IsMarkovKernel (hmsosRawFiniteTilingPatchKernel β A o r) :=
  Kernel.IsMarkovKernel.map _ (by intro s hs; trivial)

/-- Evaluating the common-carrier kernel at an actual periodic edge
field gives the pulled-back cutoff law, injected as planar data. -/
theorem hmsosRawFiniteTilingPatchKernel_periodic_eq
    [MeasurableSpace Bool] [DiscreteMeasurableSpace Bool]
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : Finset HexVertex) (o : HexVertex) (r : ℕ) (S : Finset Square)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (hident : hmsosPlanarRadiusKernel β (periodicSortingPlanarReference φ) A o r =
      hmsosPulledBackPeriodicRadiusKernel β φ A o r S hβ)
    (x : (HexVertex × HexVertex) → Bool)
    (hx : ∀ e, x e = decide
      ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ (periodicSortingPlanarReference φ).tiling)) :
    hmsosRawFiniteTilingPatchKernel β A o r ((hmsosRawRadiusPatchEdges o r).restrict x) =
      (hmsosPulledBackPeriodicRadiusKernel β φ A o r S hβ).map Sum.inl := by
  have hm : Measurable (Sum.inl : HmsosPlanarCommonList → HmsosCommonMarkedList) := by
    intro s hs
    trivial
  unfold hmsosRawFiniteTilingPatchKernel
  rw [Kernel.map_apply _ hm, Kernel.comap_apply, hmsosReadRawRadiusPatch_eq _ o r x hx,
    hmsosFiniteTilingPatchKernel_periodic_eq β φ A o r S hβ hident]

end
end TiltedIsing.Impl.Transfer
end

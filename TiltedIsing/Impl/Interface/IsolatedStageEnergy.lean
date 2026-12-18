-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.IsolatedPatchEnergy
public import TiltedIsing.Impl.Interface.IsolatedInnerReference
public import TiltedIsing.Impl.Interface.IsolatedComponentExcess

/-! # Exact energies of raw isolated reconstructions

See the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. Reference transport is proved on actual
sorting neighborhoods and then applied to the physical bond-energy
identity. These statements concern actual reconstructed spin functions.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- Both transverse endpoints of a bond touching a support lie in its
two-square neighborhood. -/
theorem axisBondColumns_mem_nbhd2 (i : Fin 3) (D : Set Square) (b : Bond)
    (ht : axisPlanePoint i b.1 ∈ D ∨ axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ D) :
    axisPlanePoint i b.1 ∈ nbhd2 D ∧
      axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ nbhd2 D := by
  have hself (x : Square) : sqStarDist x x ≤ 2 := by simp [sqStarDist_eq_supDist]
  have hn {x y : Square} (h : x = y ∨ SqStarAdj x y) : sqStarDist x y ≤ 2 := by
    rcases h with rfl | h
    · exact hself _
    · rw [sqStarDist_eq_supDist, h.2]; decide
  have hr := axisBondColumns_related i b
  rcases ht with ht | ht
  · exact ⟨mem_nbhd2_of_sqStarDist_le ht (hself _),
      mem_nbhd2_of_sqStarDist_le ht (hn (hr.imp Eq.symm (fun h => sqStarGraph.adj_symm h)))⟩
  · exact ⟨mem_nbhd2_of_sqStarDist_le ht (hn hr),
      mem_nbhd2_of_sqStarDist_le ht (hself _)⟩

/-- A finite selection of states can be summed either by its filtered
finset or by an indicator on the original subtype. -/
theorem sum_filter_subtype_selection {α : Type*} (F : Finset α)
    (p : ↥F → Prop) (e : α → ℝ) :
    (∑ a ∈ F.filter (fun a => ∃ ha : a ∈ F, p ⟨a, ha⟩), e a) =
      ∑ a : ↥F, if p a then e a.val else 0 := by
  rw [Finset.sum_filter, ← Finset.sum_attach]
  change (∑ a : ↥F, if ∃ ha : a.val ∈ F, p ⟨a.val, ha⟩ then e a.val else 0) = _
  apply Finset.sum_congr rfl
  intro a _
  have he : (∃ ha : a.val ∈ F, p ⟨a.val, ha⟩) ↔ p a := by simp
  simp only [he]

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- Exact first-stage energy of a whole-group restriction. -/
theorem interfaceRestrictedIntermediate_energy
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    (TiltedIsing.isingEnergy n
        (interfaceRestrictedIntermediate X.lower X.verticalDefects keep) : ℝ) -
        TiltedIsing.isingEnergy n φ.1 =
      ∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n a.configuration : ℝ) - TiltedIsing.isingEnergy n φ.1) := by
  have h := combineAxisDefectFamily_energy φ
    (interfaceRetainedOuterDefects X.lower X.verticalDefects keep)
    (interfaceRetainedOuterDefects_separated X.lower X.verticalDefects keep)
  have hr := congrArg (fun x : ℤ => (x : ℝ)) h
  simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_sum,
    interfaceRestrictedIntermediate] using hr

/-- Exact second-stage energy after recomputing the intermediate
reference. Neighborhood transport is discharged from the carried dots. -/
theorem interfaceRestrictedOutput_energy
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    (TiltedIsing.isingEnergy n (interfaceRestrictedOutput X.lower X.verticalDefects keep) : ℝ) -
      TiltedIsing.isingEnergy n (interfaceRestrictedIntermediate X.lower X.verticalDefects keep) =
      ∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
        ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.intermediate) := by
  let H : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨_, X.lower.intermediatePeriodic⟩
  let H' : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨_, (interfaceRestrictedStages_periodic X keep).1⟩
  have h := rebaseAxisDefectPatch_energy_of_reference_eq H H'
    (interfaceRetainedInnerDefects X.lower X.verticalDefects keep)
    (interfaceRetainedInnerDefects_separated X.lower X.verticalDefects keep) (by
      intro g hg b ht
      obtain ⟨hg, hgkeep⟩ := Finset.mem_filter.mp hg
      obtain ⟨hg', hgkeep⟩ := hgkeep
      have hn := axisBondColumns_mem_nbhd2 1 (axisSupportLift 1 g.support) b ht
      exact ⟨interfaceRestrictedIntermediate_innerNeighborhood_eq X.lower X.verticalDefects keep
        ⟨g, hg⟩ hgkeep _ hn.1,
        interfaceRestrictedIntermediate_innerNeighborhood_eq X.lower X.verticalDefects keep
        ⟨g, hg⟩ hgkeep _ hn.2⟩)
  have hr := congrArg (fun x : ℤ => (x : ℝ)) h
  simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_sum, H, H',
    interfaceRestrictedOutput] using hr

/-- Exact third-stage energy after recomputing the lower output.
The transported reference agrees on the whole retained neighborhood. -/
theorem interfaceRestrictedInterface_energy
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    (TiltedIsing.isingEnergy n (interfaceRestrictedInterface X keep) : ℝ) -
      TiltedIsing.isingEnergy n (interfaceRestrictedOutput X.lower X.verticalDefects keep) =
      ∑ d ∈ interfaceRetainedVerticalDefects X keep,
        ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.lower.finalSurface) := by
  let S : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨_, X.lower.finalPeriodic⟩
  let S' : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨_, (interfaceRestrictedStages_periodic X keep).2.1⟩
  have h := rebaseAxisDefectPatch_energy_of_reference_eq S S'
    (interfaceRetainedVerticalDefects X keep)
    (interfaceRetainedVerticalDefects_separated X keep) (by
      intro d hd b ht
      obtain ⟨hd, hdkeep⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd', hdkeep⟩ := hdkeep
      have hn := axisBondColumns_mem_nbhd2 2 (axisSupportLift 2 d.support) b ht
      have hcol (c : Cube) (hc : axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.support)) :
          interfaceRestrictedOutput X.lower X.verticalDefects keep c = X.lower.finalSurface c := by
        rcases c with ⟨x,y,z⟩
        exact (interfaceRestrictedLower_neighborhood_eq X.lower X.verticalDefects keep
          ⟨d, hd⟩ hdkeep (x,y) hc z).2
      exact ⟨hcol _ hn.1, hcol _ hn.2⟩)
  have hr := congrArg (fun x : ℤ => (x : ℝ)) h
  simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_sum, S, S',
    interfaceRestrictedInterface] using hr

/-- The allocated component excess is exactly the actual Ising
excess of its raw isolated reconstruction, the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. -/
theorem interfaceIsolatedComponent_excess
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    (TiltedIsing.isingEnergy n (interfaceRestrictedInterface X (fun D => D = C)) : ℝ) -
      TiltedIsing.isingEnergy n φ.1 =
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2 := by
  let keep := fun D => D = C
  have hH := interfaceRestrictedIntermediate_energy X keep
  have hS := interfaceRestrictedOutput_energy X keep
  have hI := interfaceRestrictedInterface_energy X keep
  rw [interfaceBaseComponentExcess_eq_retained X C]
  have ho := sum_filter_subtype_selection X.lower.outerDefects
    (fun a => keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects (Sum.inl a))))
    (fun a => (TiltedIsing.isingEnergy n a.configuration : ℝ) - TiltedIsing.isingEnergy n φ.1)
  have hi := sum_filter_subtype_selection X.lower.innerDefects
    (fun g => keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects (Sum.inr g))))
    (fun g => (TiltedIsing.isingEnergy n g.configuration : ℝ) -
      TiltedIsing.isingEnergy n X.lower.intermediate)
  have hv := sum_filter_subtype_selection X.verticalDefects
    (fun d => keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr d)))
    (fun d => (TiltedIsing.isingEnergy n d.configuration : ℝ) -
      TiltedIsing.isingEnergy n X.lower.finalSurface)
  unfold interfaceRetainedOuterDefects at hH
  unfold interfaceRetainedInnerDefects at hS
  unfold interfaceRetainedVerticalDefects at hI
  rw [ho] at hH
  rw [hi] at hS
  rw [hv] at hI
  simp only [keep, ← SimpleGraph.ConnectedComponent.mem_supp_iff] at hH hS hI
  linarith

end
end TiltedIsing.Impl.Interface

/-!
## Helper isolated-component physical excess

```lean
theorem interfaceIsolatedComponent_excess
 (X: CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
 (C: (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent):
 (TiltedIsing.isingEnergy n (interfaceRestrictedInterface X (fun D => D = C)): ℝ) -
 TiltedIsing.isingEnergy n φ.1 =
 (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2
```

* the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]: `X C` range over actual complete histories and
 their base components; no additional hypothesis is imposed.
* Isolated interface: the literal reconstruction with `fun D => D = C`.
* Actual excess: the difference of the frozen `isingEnergy` values.
* Retained allocation: the existing component carrier's second coordinate.
* Identity: the displayed equality, proved by exact bond-energy additivity,
 reference transport at retained states, telescoping, and flattening the
 actual finite component sums. No no-bubble identity is assumed.
-/

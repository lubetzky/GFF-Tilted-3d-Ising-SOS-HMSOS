-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgApplication
import TiltedIsing.Impl.RG.CoefficientRgWeakAdmission
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance

/-! # Cofinality and degenerate cases for the general coefficient-RG statement -/

@[expose] public section
namespace TiltedIsing.Impl.RG.Weak51
open TiltedIsing Lozenge Transfer Filter Topology
noncomputable section

open Set
open scoped Classical

/-- A nonempty compact slope range with diagonal admission admits tori above every scale. -/
theorem eventually_exists_torus_ge_scale {K} {F : TemperatureIndexedFamily (ℝ × ℝ)} (hK : CompactPositiveSlopes K)
    (hk : K.Nonempty) (hd : CoefficientRgContainsDiagonalTori F K) :
    ∀ᶠ β : ℝ in atTop, ∀ N : ℕ, ∃ T ∈ (F.slice β).tori, N ≤ (T.scale : ℕ) := by
  obtain ⟨⟨x,y⟩,h⟩ := hk
  obtain ⟨U,hU,hdiag⟩ := hd
  obtain ⟨n,a,b,hw⟩ := hmsosWindingsConverge_exists x y (hK.2 _ h).1 (hK.2 _ h).2
  have hs := (hw.2.1.prodMk_nhds hw.2.2).eventually (mem_nhdsSet_iff_forall.mp hU _ h)
  filter_upwards [hdiag] with β ⟨n₀,had⟩
  intro N
  obtain ⟨k,hk,hs'⟩ := ((hw.1.eventually_ge_atTop (max N n₀)).and hs).exists
  obtain ⟨T,hT,he,_⟩ := (F.slice β).contains_diagonal _
    (had _ _ _ ((le_max_right _ _).trans hk) hs')
  exact ⟨T,hT,he ▸ (le_max_left _ _).trans hk⟩

theorem not_interactingWitnessEvent_empty {T : RGTorusShape} (x) (s) (M : RGTorusPerfectEdgeMatching T) :
    ¬ interactingWitnessEvent (T := T) ∅ x s M.1 := by simp [interactingWitnessEvent]

theorem containsDiagonalTori_empty (G : TemperatureIndexedFamily (ℝ × ℝ)) : CoefficientRgContainsDiagonalTori G ∅ := by
  exact ⟨∅,subset_interior_iff_mem_nhdsSet.mp (Set.empty_subset _),
    Eventually.of_forall fun _ => ⟨0,fun _ _ _ _ h => False.elim h⟩⟩

theorem not_eventually_bounded_scale_of_admissible {F : Family} (ha : Admissible F) (hK : F.K.Nonempty) :
    ¬ ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ T ∈ (F.D.slice β).tori, (T.scale : ℕ) ≤ N := by
  intro h
  obtain ⟨_,hc,⟨N,hN⟩⟩ := ((eventually_exists_torus_ge_scale ha.1 hK ha.2.2.2).and h).exists
  obtain ⟨T,hT,hs⟩ := hc (N+1)
  exact (Nat.not_succ_le_self N) (hs.trans (hN T hT))

theorem not_eventually_inactive_of_admissible {F : Family} (ha : Admissible F) :
    ¬ ∀ᶠ β : ℝ in atTop, β ∉ (F.D.slice β).betaRange := by
  intro h
  obtain ⟨_,hy,hn⟩ := (ha.2.2.1.and h).exists
  exact hn hy

theorem exists_hmsosMarkedFamily_cofinal :
    ∃ F : Family, Admissible F ∧ (1,1) ∈ F.K ∧
      ∀ᶠ β : ℝ in atTop, ∀ N : ℕ, ∃ T ∈ (F.D.slice β).tori, N ≤ (T.scale : ℕ) := by
  let hK := compactPositiveSlopes_singleton 1 1 one_pos one_pos
  have ha := hmsosMarkedFamily_admissible _ hK
  exact ⟨hmsosMarkedFamily _ hK,ha,Set.mem_singleton _,eventually_exists_torus_ge_scale hK (Set.singleton_nonempty _) ha.2.2.2⟩

theorem eventually_eventually_mem_diagonalTori {F : Family} (ha : Admissible F) {x y : ℝ} (hx : (x,y) ∈ F.K)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding x y Θ) :
    ∀ᶠ β : ℝ in atTop, ∀ᶠ n : ℕ+ in atTop, (n,(Θ n).1,(Θ n).2) ∈ (F.D.slice β).diagonalTori := by
  obtain ⟨U,hU,hD⟩ := ha.2.2.2
  have hr := (hΘ.1.prodMk_nhds hΘ.2).eventually (mem_nhdsSet_iff_forall.mp hU _ hx)
  filter_upwards [hD] with β ⟨N,hN⟩
  filter_upwards [hr,tendsto_PNat_val_atTop_atTop.eventually_ge_atTop N] with n hn hs
  exact hN _ _ _ hs hn

theorem witnessTail_of_no_finite_ratios {F : Family} (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (hn : ∀ n a b : ℕ+, ((a : ℝ)/n,(b : ℝ)/n) ∉ F.K) : WitnessTail F m := by
  exact ⟨1,1,one_pos,one_pos,Eventually.of_forall fun _ _ => ⟨0,fun n a b _ h => False.elim (hn n a b h)⟩⟩

theorem conclusions_of_empty_slopes {F : Family} (he : F.K = ∅) : Conclusions F := by
  constructor
  · intro x y hx
    exact False.elim (he ▸ hx : (x,y) ∈ (∅ : Set _))
  · intro m _
    exact witnessTail_of_no_finite_ratios m (by simp [he])

end
end TiltedIsing.Impl.RG.Weak51
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgPlanarEnvelopes

/-! # Rooted planar counts on generic patterns

§4 [`sec:model-grassmann`]; §6.2.3 [`sec:hmsos-rooting`]. Removing reference labels is injective:
actual HMSOS edges are always ordered from black to white.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- Nonzero thin or fat coefficients have an actual containing reference. -/
theorem hmsosRgPlanarParts_extendable (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : RGPlanarPattern)
    (h : (hmsosRgPlanarParts β hR P).2.1 ≠ 0 ∨
      (hmsosRgPlanarParts β hR P).2.2 ≠ 0) : HmsosRgPlanarExtendable P := by
  by_contra he
  simp only [hmsosRgPlanarParts,dif_neg he] at h
  simp at h

/-- The finite edge realization does not identify distinct generic patterns. -/
theorem hmsosRgPlanarEdges_injective : Function.Injective hmsosRgPlanarEdges := by
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  rw [← hmsosRgPlanarEdges_coe P,← hmsosRgPlanarEdges_coe Q,h]

/-- Forgetting edge order is injective across actual planar HMSOS references. -/
theorem hmsosRgPlanarUnordered_injective (P Q : RGPlanarPattern)
    (hP : HmsosRgPlanarExtendable P) (hQ : HmsosRgPlanarExtendable Q)
    (h : sixUnionUnorderedPattern (hmsosRgPlanarEdges P) =
      sixUnionUnorderedPattern (hmsosRgPlanarEdges Q)) : P = Q := by
  obtain ⟨φ,hφ⟩ := hP
  obtain ⟨ψ,hψ⟩ := hQ
  have hblackP : ∀ e ∈ hmsosRgPlanarEdges P, e.1.2 = true := by
    intro e he
    exact planarReference_edge_black φ (hφ (P.2.1.mem_toFinset.mp he))
  have hblackQ : ∀ e ∈ hmsosRgPlanarEdges Q, e.1.2 = true := by
    intro e he
    exact planarReference_edge_black ψ (hψ (Q.2.1.mem_toFinset.mp he))
  have heq (e f : HexVertex × HexVertex)
      (he : e ∈ hmsosRgPlanarEdges P) (hf : f ∈ hmsosRgPlanarEdges Q)
      (h : s(e.1,e.2) = s(f.1,f.2)) : e = f := by
    rcases Sym2.eq_iff.mp h with hh | hh
    · exact Prod.ext hh.1 hh.2
    · have hfb : f.1 = blackVertex f.1.1 := Prod.ext rfl (hblackQ f hf)
      have ha := Q.1.2.1 f (Q.2.1.mem_toFinset.mp hf)
      rw [hfb] at ha
      obtain ⟨i,hi⟩ := (honeycomb_adj_black_iff _ _).mp ha
      have hc := congrArg Prod.snd hh.1
      simp only [hblackP e he,hi,whiteVertex] at hc
      contradiction
  apply hmsosRgPlanarEdges_injective
  apply Finset.ext
  intro e
  constructor
  · intro he
    have hm : s(e.1,e.2) ∈ sixUnionUnorderedPattern (hmsosRgPlanarEdges Q) := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨e,he,rfl⟩
    obtain ⟨f,hf,hfe⟩ := Finset.mem_image.mp hm
    exact heq e f he hf hfe.symm ▸ hf
  · intro he
    have hm : s(e.1,e.2) ∈ sixUnionUnorderedPattern (hmsosRgPlanarEdges P) := by
      rw [h]
      exact Finset.mem_image.mpr ⟨e,he,rfl⟩
    obtain ⟨f,hf,hfe⟩ := Finset.mem_image.mp hm
    exact heq f e hf he hfe ▸ hf

/-- The generic planar thin rooted family injects into the source family. -/
theorem hmsosRgPlanarThinRootedCount_le (β : ℝ) (hR : 2 ≤ historyRadius β)
    (root : HexVertex) (s : ℕ) :
    (rgPlanarRootedPatterns root s (fun P => (hmsosRgPlanarParts β hR P).2.1 ≠ 0)).ncard ≤
      (rootedMixedThinPatterns β hR root s).ncard := by
  obtain ⟨C,hC,he⟩ := mixedEnvelopes_thinCount
  apply Set.ncard_le_ncard_of_injOn hmsosRgPlanarEdges (ht := (he β hR root s).1)
  · rintro P ⟨hs,hc,hr⟩
    obtain ⟨φ,hφ⟩ := hmsosRgPlanarParts_extendable β hR P (Or.inl hc)
    rw [hmsosRgPlanarParts_eq β hR P φ hφ] at hc
    refine ⟨by simpa using hs,?_,hmsosRgPlanarEdges_connected P,φ,by simpa using hφ,hc⟩
    simpa only [← Finset.mem_coe,hmsosRgPlanarEdges_support] using hr
  · exact fun P _ Q _ h => hmsosRgPlanarEdges_injective h

/-- The generic planar fat rooted family injects into the unlabelled source family. -/
theorem hmsosRgPlanarFatRootedCount_le (β : ℝ) (hR : 2 ≤ historyRadius β)
    (root : HexVertex) (s : ℕ)
    (hf : (rootedMixedFatPatterns β hR root s).Finite) :
    (rgPlanarRootedPatterns root s (fun P => (hmsosRgPlanarParts β hR P).2.2 ≠ 0)).ncard ≤
      (rootedMixedFatPatterns β hR root s).ncard := by
  apply Set.ncard_le_ncard_of_injOn (fun P => sixUnionUnorderedPattern (hmsosRgPlanarEdges P)) (ht := hf)
  · rintro P ⟨hs,hc,hr⟩
    obtain ⟨φ,hφ⟩ := hmsosRgPlanarParts_extendable β hR P (Or.inr hc)
    rw [hmsosRgPlanarParts_eq β hR P φ hφ] at hc
    refine ⟨?_,φ,hmsosRgPlanarEdges P,by simpa using hs,rfl,hc⟩
    rw [sixUnionUnorderedPattern_support]
    simpa only [← Finset.mem_coe,hmsosRgPlanarEdges_support] using hr
  · intro P hP Q hQ he
    exact hmsosRgPlanarUnordered_injective P Q
      (hmsosRgPlanarParts_extendable β hR P (Or.inr hP.2.1))
      (hmsosRgPlanarParts_extendable β hR Q (Or.inr hQ.2.1)) he

end
end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeAssembly
public import TiltedIsing.Impl.Interface.InterfaceBallBox
public import TiltedIsing.Impl.Interface.InterfaceBallLift
import TiltedIsing.Impl.Lozenge.TorusBounds

/-! # Planar observations on an embedded patch

A restricted group whose triangle footprint has an embedded representative
with a one-step margin has a finite planar component. This gives the planar
support needed for the kernel-law consumer (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- The observed restricted law is planar when each supported group's
triangles have a representative inside a finite embedded one-step patch. -/
theorem interfaceKernelLawRestrictedSites_planar_of_embedded_support {C₀ : ℕ}
    {n Θ₁ Θ₂ : ℕ+}
    (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (W : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (visible : Finset (InterfaceFaceOf n Θ₁ Θ₂) → Prop)
    (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
      U β hn M.1 M.2 keep W ≠ ⊤) (A : Finset (ℤ × ℤ))
    (Q : Set HexVertex) (hQ : Q.Finite)
    (hi : Set.InjOn (quotientHex (diagonalLattice n Θ₁ Θ₂)) Q)
    (hx : ∀ x : A, blackVertex x.1 ∈ Q)
    (h : ∀ groups ∈ (interfacePerturbedRestrictedKernelOfFiniteSum
      U β hn M.1 M.2 keep enl W visible hf).support, ∀ x : A,
      ∀ G ∈ groups.filter (fun G => InterfaceGroupMeets enl G x.1),
      ∃ T : Set HexVertex, T ⊆ Q ∧
        (∀ u ∈ T, ∀ v, honeycomb.Adj u v → v ∈ Q) ∧
        interfaceGroupTriangles enl G = quotientHex (diagonalLattice n Θ₁ Θ₂) '' T) :
    ∀ᵐ s ∂(interfaceKernelLawRestrictedSites U β hn M keep enl W visible hf A).toMeasure,
      ∀ x : A, (s x).isSome := by
  apply interfaceKernelLawRestrictedSites_planar_of_support U β hn M keep enl W visible hf A
  intro groups hg x G hG
  obtain ⟨T, hT, hstar, he⟩ := h groups hg x G hG
  unfold PlanarAt
  apply hQ.subset
  rw [he]
  have inT {v : HexVertex} (hv : v ∈ Q)
      (hm : v ∈ planarPreimage (diagonalLattice n Θ₁ Θ₂)
        (quotientHex (diagonalLattice n Θ₁ Θ₂) '' T)) : v ∈ T := by
    obtain ⟨w, hw, hwv⟩ := hm
    exact (hi (hT hw) hv hwv) ▸ hw
  intro v hv
  have hs : blackVertex x.1 ∈ T := inT (hx x) hv.1
  have hp := hv.2
  have ht : v ∈ T := by
    induction hp with
    | refl => exact hs
    | @tail u v hp huv ih =>
      exact inT (hstar u (ih ⟨hv.1, hp⟩) v huv.2.2) huv.2.1
  exact hT ht

/-- Window containment supplies the embedded representatives for every
actual group in the support of the restricted law. -/
theorem interfaceKernelLawRestrictedSites_planar_of_embedded_window {C₀ : ℕ}
    {n Θ₁ Θ₂ : ℕ+}
    (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (W : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (visible : Finset (InterfaceFaceOf n Θ₁ Θ₂) → Prop)
    (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
      U β hn M.1 M.2 keep W ≠ ⊤) (A : Finset (ℤ × ℤ))
    (Q T : Set HexVertex) (hQ : Q.Finite) (hT : T ⊆ Q)
    (hstar : ∀ u ∈ T, ∀ v, honeycomb.Adj u v → v ∈ Q)
    (hi : Set.InjOn (quotientHex (diagonalLattice n Θ₁ Θ₂)) Q)
    (hx : ∀ x : A, blackVertex x.1 ∈ Q)
    (hW : (↑(W.biUnion fun q => interfaceQuotientPlaquetteTriangles q.1) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      quotientHex (diagonalLattice n Θ₁ Θ₂) '' T) :
    ∀ᵐ s ∂(interfaceKernelLawRestrictedSites U β hn M keep enl W visible hf A).toMeasure,
      ∀ x : A, (s x).isSome := by
  apply interfaceKernelLawRestrictedSites_planar_of_embedded_support U β hn M keep enl W visible hf A Q hQ hi hx
  intro groups hg x G hG
  change groups ∈ ((PMF.normalize (interfacePerturbedWindowWeight U β hn M.1 M.2 keep enl W)
    (interfacePerturbedWindowWeight_normalizer_ne_zero U β hn M.1 M.2 keep enl W)
    (ne_top_of_le_ne_top hf (interfacePerturbedWindowWeight_sum_le U β hn M.1 M.2 keep enl W))).map
      (interfacePerturbedWindowObservation enl visible)).support at hg
  obtain ⟨S, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hg
  have hG' : G ∈ interfacePerturbedRegroupedComponents S.1.1 enl :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).1
  have hGW := S.2 G hG'
  have htri : interfaceGroupTriangles enl G ⊆
      quotientHex (diagonalLattice n Θ₁ Θ₂) '' T := by
    intro z hz
    apply hW
    obtain ⟨q, hq, hz⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨q, hGW hq, hz⟩
  refine ⟨{v ∈ T | quotientHex (diagonalLattice n Θ₁ Θ₂) v ∈ interfaceGroupTriangles enl G},
    fun v hv => hT hv.1, fun u hu v huv => hstar u hu.1 v huv, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨v, hv, rfl⟩ := htri hz
    exact ⟨v, ⟨hv, hz⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact hv.2

/-- The actual ball-restricted law has planar site observations when the
coordinate ball containing the window and one layer of neighbours embeds. -/
theorem interfaceKernelLawRestrictedSites_planar_of_ball {C₀ : ℕ}
    {n Θ₁ Θ₂ : ℕ+}
    (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (visible : Finset (InterfaceFaceOf n Θ₁ Θ₂) → Prop)
    (o : DiagonalPoint) (r : ℝ)
    (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
      U β hn M.1 M.2 keep (interfacePerturbedWindowFaces (interfaceReferenceSurface M)
        (sosTriangleBall n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ o) r)) ≠ ⊤)
    (A : Finset (ℤ × ℤ))
    (hA : ∀ x ∈ A, hexL1 x (⌊o.1⌋, ⌊o.2⌋) ≤ ⌈3 * r⌉ + 5)
    (hsmall : 2 * (⌈3 * r⌉ + 5) < (n : ℤ)) :
    ∀ᵐ s ∂(interfaceKernelLawRestrictedSites U β hn M keep enl
      (interfacePerturbedWindowFaces (interfaceReferenceSurface M)
        (sosTriangleBall n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ o) r)) visible hf A).toMeasure,
      ∀ x : A, (s x).isSome := by
  let p : HexCoord := (⌊o.1⌋, ⌊o.2⌋)
  let R : ℤ := ⌈3 * r⌉ + 4
  let Q := ballCore p (R + 1)
  let T := ballCore p R
  have hQ : Q.Finite := by
    apply ((Set.finite_Icc (p.1 - (R + 1), p.2 - (R + 1))
      (p.1 + (R + 1), p.2 + (R + 1))).prod
      (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset
    intro v hv
    have h : |v.1.1 - p.1| + |v.1.2 - p.2| ≤ R + 1 := hv
    obtain ⟨hl, hu⟩ := abs_le.mp (show |v.1.1 - p.1| ≤ R + 1 by linarith [abs_nonneg (v.1.2 - p.2)])
    obtain ⟨hl', hu'⟩ := abs_le.mp (show |v.1.2 - p.2| ≤ R + 1 by linarith [abs_nonneg (v.1.1 - p.1)])
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, Set.mem_univ _⟩
  have hi : Set.InjOn (quotientHex (diagonalLattice n Θ₁ Θ₂)) Q := by
    intro v hv w hw he
    obtain ⟨hm, hc⟩ := (quotientHex_eq_iff _ v w).mp he
    have hdist : hexL1 (v.1 - w.1) 0 ≤ 2 * (R + 1) := by
      have h := hexL1_triangle v.1 p w.1
      have h' := hexL1_comm p w.1
      have hv' : hexL1 v.1 p ≤ R + 1 := hv
      have hw' : hexL1 w.1 p ≤ R + 1 := hw
      simp only [hexL1, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sub_zero] at h h' hv' hw' ⊢
      omega
    have hc' : v.1 = w.1 := by
      by_contra hne
      have hh := diagonalLattice_shortest n Θ₁ Θ₂ (v.1 - w.1) hm (sub_ne_zero.mpr hne)
      simp only [hexL1, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sub_zero] at hdist
      simp only [Prod.fst_sub, Prod.snd_sub] at hh
      dsimp [R] at hdist
      omega
    exact Prod.ext hc' hc
  apply interfaceKernelLawRestrictedSites_planar_of_embedded_window U β hn M keep enl _ visible hf A Q T hQ
  · intro v hv
    change hexL1 v.1 p ≤ R + 1
    change hexL1 v.1 p ≤ R at hv
    omega
  · intro u hu v huv
    change hexL1 v.1 p ≤ R + 1
    change hexL1 u.1 p ≤ R at hu
    have h := hexL1_triangle v.1 u.1 p
    have h' := hexL1_adj_le_one huv.symm
    omega
  · exact hi
  · intro x
    have hx := hA x.1 x.2
    change hexL1 x.1 p ≤ R + 1
    dsimp [p, R] at *
    omega
  · intro z hz
    obtain ⟨q, hq, hzq⟩ := Finset.mem_biUnion.mp hz
    have hball := (Finset.mem_filter.mp hq).2 hzq
    obtain ⟨v, hv, hvR⟩ := interfaceBallTriangle_lift n Θ₁ Θ₂ o r z hball
    exact ⟨v, hvR, hv⟩

end
end TiltedIsing.Impl.Interface

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalQuotientTranslation
public import TiltedIsing.Impl.Tetris.QuotientPeriodicCounts

/-! # Quotient excess is invariant under spatial translation

§4.1.1 [`sec:canonical-extension`]. Finite vertex and direction-labelled edge sums are
reindexed by a quotient translation, with representative changes removed
by physical periodicity. No cut-open planar support is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- Dots at any representative of a quotient site have the same count. -/
theorem quotientConfig_dots_mk_eq (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ) (x : Square) :
    dots σ x = dots σ (quotientSiteRepresentative Q (QuotientAddGroup.mk x)) := by
  obtain ⟨p,hp⟩ := quotientRepresentative_period Q x
  exact (congrArg (dots σ) hp).trans (quotientConfig_dots_period Q σ hσ p _)

/-- A translated representative edge has the same arrow-minimum count
as the representative edge at its translated quotient base. -/
theorem quotientConfig_arrMin_mk_eq (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ)
    (x : Square) (d : Fin 2) :
    arrMin σ (x,x+quotientDirectionVector d) =
      arrMin σ (quotientEdgeLift Q (QuotientAddGroup.mk x,d)) := by
  obtain ⟨p,hp⟩ := quotientRepresentative_period Q x
  have hy : x+quotientDirectionVector d =
      (quotientSiteRepresentative Q (QuotientAddGroup.mk x)+quotientDirectionVector d) +
        (p.1 : Square) := by
      calc
        x+quotientDirectionVector d =
          (quotientSiteRepresentative Q (QuotientAddGroup.mk x)+(p.1 : Square)) +
            quotientDirectionVector d := congrArg (fun x => x+quotientDirectionVector d) hp
        _ = _ := by abel
  have he : (x,x+quotientDirectionVector d) =
      (quotientSiteRepresentative Q (QuotientAddGroup.mk x)+(p.1 : Square),
        (quotientSiteRepresentative Q (QuotientAddGroup.mk x)+quotientDirectionVector d)+
          (p.1 : Square)) := Prod.ext hp hy
  rw [he]
  unfold arrMin
  rw [quotientConfig_arrows_period Q σ hσ p,
    quotientConfig_arrows_period Q σ hσ p]
  rfl

/-- Spatial translation preserves the actual finite-carrier excess,
for arbitrary quotient supports, including wrapping supports. -/
theorem quotientPreimageExcessOn_latticeShift (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ)
    (v : Cube) (D : Set (TransverseQuotientSites Q)) :
    quotientPreimageExcessOn Q (latticeShiftSpin v σ)
      {q | q + QuotientAddGroup.mk (v.1,v.2.1) ∈ D} =
      quotientPreimageExcessOn Q σ D := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let e : TransverseQuotientSites Q ≃ TransverseQuotientSites Q :=
    Equiv.addRight (QuotientAddGroup.mk (v.1,v.2.1))
  let f : QuotientEdgeOrbit Q ≃ QuotientEdgeOrbit Q := e.prodCongr (Equiv.refl _)
  have hd (q : TransverseQuotientSites Q) :
      dots (latticeShiftSpin v σ) (quotientSiteRepresentative Q q) =
        dots σ (quotientSiteRepresentative Q (e q)) := by
    rw [latticeShiftSpin_dots]
    have he := quotientConfig_dots_mk_eq Q σ hσ
      (quotientSiteRepresentative Q q + (v.1,v.2.1))
    rw [QuotientAddGroup.mk_add,quotientSiteRepresentative_spec] at he
    exact he
  have ha (a : QuotientEdgeOrbit Q) :
      arrMin (latticeShiftSpin v σ) (quotientEdgeLift Q a) =
        arrMin σ (quotientEdgeLift Q (f a)) := by
    change arrMin (latticeShiftSpin v σ)
      (quotientSiteRepresentative Q a.1,
        quotientSiteRepresentative Q a.1+quotientDirectionVector a.2) = _
    simp only [arrMin,latticeShiftSpin_arrows]
    have he : quotientSiteRepresentative Q a.1 + quotientDirectionVector a.2 + (v.1,v.2.1) =
        (quotientSiteRepresentative Q a.1 + (v.1,v.2.1)) + quotientDirectionVector a.2 := by abel
    rw [he]
    change arrMin σ (quotientSiteRepresentative Q a.1 + (v.1,v.2.1),
      (quotientSiteRepresentative Q a.1 + (v.1,v.2.1)) + quotientDirectionVector a.2) = _
    have hh := quotientConfig_arrMin_mk_eq Q σ hσ
      (quotientSiteRepresentative Q a.1 + (v.1,v.2.1)) a.2
    rw [QuotientAddGroup.mk_add,quotientSiteRepresentative_spec] at hh
    exact hh
  have ht (a : QuotientEdgeOrbit Q) :
      quotientEdgeTouchesSupport {q | q + QuotientAddGroup.mk (v.1,v.2.1) ∈ D} a ↔
        quotientEdgeTouchesSupport D (f a) := by
    change (a.1 + QuotientAddGroup.mk (v.1,v.2.1) ∈ D ∨
      quotientEdgeHead a + QuotientAddGroup.mk (v.1,v.2.1) ∈ D) ↔ _
    have he : quotientEdgeHead (f a) =
        quotientEdgeHead a + QuotientAddGroup.mk (v.1,v.2.1) := by
      change (a.1+QuotientAddGroup.mk (v.1,v.2.1)) +
        QuotientAddGroup.mk (quotientDirectionVector a.2) =
        (a.1+QuotientAddGroup.mk (quotientDirectionVector a.2)) +
          QuotientAddGroup.mk (v.1,v.2.1)
      abel
    change _ ↔ (a.1+QuotientAddGroup.mk (v.1,v.2.1) ∈ D ∨ quotientEdgeHead (f a) ∈ D)
    rw [he]
  unfold quotientPreimageExcessOn
  apply congrArg₂ (fun a b : ℕ => a + 2*b)
  · calc
      _ = ∑ q : TransverseQuotientSites Q,
          if e q ∈ D then dots σ (quotientSiteRepresentative Q (e q))-1 else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        rw [hd]
        rfl
      _ = _ := e.sum_comp (fun q => if q ∈ D then dots σ (quotientSiteRepresentative Q q)-1 else 0)
  · calc
      _ = ∑ a : QuotientEdgeOrbit Q,
          if quotientEdgeTouchesSupport D (f a) then arrMin σ (quotientEdgeLift Q (f a)) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        rw [ht,ha]
      _ = _ := f.sum_comp (fun a => if quotientEdgeTouchesSupport D a then arrMin σ (quotientEdgeLift Q a) else 0)

end
end TiltedIsing.Impl.RG

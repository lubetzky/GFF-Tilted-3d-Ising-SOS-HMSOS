-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterOutgoingNativeWord
import Mathlib.Tactic

/-! # Signed native UV emissions on their outgoing sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The signed outgoing UV line, including the original conversion to
the shell site field and the orientation phase of the chosen image. -/
@[expose] noncomputable def physicalT3OuterSiteLine
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    (colour : Fin 2) (x z : HexCoord) (γ : Γ[T]) : ℂ :=
  physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) (decide (colour = 0)) *
      physicalTorusOuterOutgoingImage cut y r colour x (z, colour = 0) γ

/-- Both outgoing flavours at a fixed site, in the original slow
projector. The site-line coefficient is common to the two flavours. -/
@[expose] noncomputable def physicalT3OuterProjectedSite
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (colour : Fin 2) (q : Q[T]) :
    GeneratorSpace G.modes :=
  G.projection O 0 (∑ ω : Fin 2, physicalT3SiteGenerator G (movingNativeChart O)
    ((if colour = 0 then jetWhiteLabel ω else jetBlackLabel ω, JetMultiIndex.zero),
      torusFirstStepModeQuotientEquiv T q))

/-- The original physical UV generator is a signed sum over each
outgoing site once, with the complete image sum inside that site.
The projection acts on the emitted site vector. -/
theorem physicalT3_outerSiteMap_eq_signedSiteSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card Q[T]) × Fin 2) (x : HexCoord)
    (o : Q[T] → HexCoord)
    (hx : (x : Q[T]) = rgBerezinCoordinateIndex T p.1)
    (ho : ∀ q, (o q : Q[T]) = q) :
    physicalTorusOuterSiteMap G O cut r out (physicalTorusOuterWordVector p) =
      ∑ q : Q[T], (∑' γ : Γ[T], physicalT3OuterSiteLine cut G.twist r p.2 x (o q) γ) •
        physicalT3OuterProjectedSite G O p.2 q := by
  classical
  funext j
  let lift (i : Fin (2*d)) : HexVertex := (o (out i).1, (out i).2)
  have hlift (i : Fin (2*d)) : quotientHex (rgPeriodLattice T.basis) (lift i) = out i :=
    Prod.ext (ho _) rfl
  obtain ⟨habs, hsum⟩ := physicalT3_outerOutgoing_siteCoord_hasSum G O cut r out p j x lift hx hlift
  rw [← hsum.tsum_eq, habs.of_norm.tsum_prod, tsum_fintype]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← out.symm.sum_comp]
  simp only [lift, Equiv.apply_symm_apply]
  let row (a : Q[T] × Bool) (γ : Γ[T]) :=
    physicalTorusOuterOutgoingImage cut G.twist r p.2 x (o a.1, a.2) γ *
      G.projection O 0
        (physicalT3OuterOutgoingSiteUnit T G.twist (r / Real.sqrt cut.cutoff.d.val)
          (r * Real.sqrt cut.cutoff.d.val) a.2 •
          ∑ w : Fin 2, physicalT3SiteGenerator G (movingNativeChart O)
            ((if a.2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
              torusFirstStepModeQuotientEquiv T a.1)) j
  change (∑ a : Q[T] × Bool, ∑' γ, row a γ) = _
  have hsplit : (∑ a : Q[T] × Bool, ∑' γ, row a γ) =
      ∑ q : Q[T], ∑ b : Bool, ∑' γ, row (q,b) γ := by
    convert Fintype.sum_prod_type (fun a : Q[T] × Bool => ∑' γ, row a γ) using 1
    apply Finset.sum_congr
    · ext a
      simp only [Finset.mem_univ]
    · intro a _
      rfl
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_eq_single (decide (p.2 = 0))]
  · rw [← tsum_mul_right]
    apply tsum_congr
    intro γ
    simp only [row, physicalT3OuterSiteLine,
      physicalT3OuterProjectedSite, decide_eq_true_eq, map_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  · intro b _ hb
    have hzero (γ : Γ[T]) : physicalTorusOuterOutgoingImage cut G.twist r p.2 x (o q,b) γ = 0 := by
      by_cases hc : p.2 = 0
      · have h : b = false := by simpa [hc] using hb
        simp [physicalTorusOuterOutgoingImage, hc, h]
      · have h : b = true := by simpa [hc] using hb
        simp [physicalTorusOuterOutgoingImage, hc, h]
    simp [row, hzero]
  · simp

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkReservedMass
import Mathlib.Tactic

/-! # Absolute scalar and marked series from the actual torus charts -/

public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Dimers Grassmann

/-- The total absolute scalar Taylor series at a common source radius. -/
@[expose] noncomputable def torusFirstTreesActualConstantTaylorMass
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c ρ : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ) : ℝ≥0∞ :=
  ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
    (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ENNReal.ofReal
      (torusFirstTreesSourceCoefficient i.2 m * ρ^(m.sum (fun _ k => k)) *
        ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base ∅‖)) /
      ((i.1+1).factorial : ℝ≥0∞)

/-- Sum the actual spatial series using one set of positive chart activities.
The interaction-root charge and the source-root charge in the scalar bound
remain separate. The marked bound also allows marks with no output legs. -/
theorem torusFirstTrees_chartSeries_le_of_rootedRates
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)}
    {d : ℕ} (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ)
    (hξ : ξ ∈ D.parameterRange) (hT : T ∈ D.tori)
    (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (cut : TorusFirstStepCutoff)
    (fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (s η ε c ρ L v : ℝ) (hs : 0 ≤ s) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hL : 1 ≤ L) (hv : 0 < v)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (Cg u : ℝ) (G δ H : ℝ≥0∞) (hH : H ≠ ⊤) :
    let w := cut.cutoff.weights
    let Γ := rgPeriodLattice T.basis
    let V := QuotientHexVertex Γ
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let q := 2*s + ε
    let A (_ : RGTorusEdgeOrbit T) := (ρ : ℂ)
    let k x z := 2 * torusFirstTreesStencilEdge Γ (2*s) (torusFirstStepActualFastPhysicalValue cut.cutoff y) x z
    let free := ENNReal.ofReal (L^2 * Real.exp (12*s))
    let freeReserve := ENNReal.ofReal (Real.exp (2*η)) * free
    let E := freeReserve * ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v))
    let den := 1 - 4 * (G * (δ + 3*E) / ENNReal.ofReal v)
    let Broot := (δ + 3*E) / den
    let base := torusFirstTreesInputBaseScalar (F := F) D β ξ hT w y
    (∀ x, (∑' z, k x z) ≤ G) →
    (∀ root : V, (∑' x : V, ENNReal.ofReal
      (Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 root.1))) ≤ H) →
    Broot ≠ ⊤ →
    (∀ P, ((fatChart P).patchMatrix w y).det ≠ 0) →
    ∀ W B, TorusFirstStepCorrectGramRepresentation cut.cutoff Γm τ Cg u W B →
    (∀ (P : RGTorusPattern T) (z : ℂ), (TorusFirstTreesInputChart.ordinary P).activity
      cut y q (c*Real.exp q) z W B ≤ ‖z‖ * L^(2*rgTorusPatternSize P)) →
    let thin P := ENNReal.ofReal ((TorusFirstTreesInputChart.ordinary P).activity cut y q (c*Real.exp q)
      (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P * rgTorusPatternSourceMultiplier P A) W B)
    let fat P := ENNReal.ofReal ((fatChart P).activity cut y q (c*Real.exp q)
      (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P * rgTorusPatternSourceMultiplier P A) W B)
    (∀ root : V, (∑' P, if root ∈ rgTorusPatternSupport P then
      (thin P + fat P) * TiltedIsing.Impl.rootedTreeExpWeight
        (ENNReal.ofReal (v + 6*s + η)) (rgTorusPatternSupport P) else 0) ≤ δ) →
    letI : Finite V := T.quotient_finite
    letI : Fintype V := Fintype.ofFinite V
    (∀ root : V, torusFirstTreesActualMarkedTaylorMass cut y c (s/2) ρ out base root ≤
      Broot * (1+2*H) ∧ torusFirstTreesActualMarkedTaylorMass cut y c (s/2) ρ out base root ≠ ⊤) ∧
    (torusFirstTreesActualConstantTaylorMass cut y c ρ out base ≤
      ((Fintype.card V : ℝ≥0∞) * δ + (F.card : ℝ≥0∞) * (2*E)) / den) ∧
    ∀ root : V, torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root ≤
      Broot * (2*H) := by
  intro w Γ V Γm τ q A k free freeReserve E den Broot base hrow hprofile hBroot hdet W B hrep ho thin fat hrate
  let interaction P := (thin P + fat P) *
    ENNReal.ofReal (Real.exp (2*s*(3*(rgTorusPatternSupport P).card)))
  let reserve P := ENNReal.ofReal (Real.exp (η*(rgTorusPatternSupport P).card)) * interaction P
  have hi (x : V) :
      (∑' P, if x ∈ rgTorusPatternSupport P then reserve P *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P)
        else 0) ≤ δ :=
    (torusFirstTrees_rootMass_sizeReserve_le (fun P => thin P + fat P)
      s η v hs hη hv.le x).trans (hrate x)
  have hy j : ‖y j‖ = 1 := by
    fin_cases j
    · simp [hy0]
    · exact hy1
    · exact hy2
  have hA (e : RGTorusEdgeOrbit T) (_ : e ∈ F) : ‖A e‖ ≤ ρ := by
    simp [A, Complex.norm_real, abs_of_nonneg hρ]
  let support := torusFirstTreesInputSupport (T := T) (F := F)
  let activity := torusFirstTreesCombinedActivity (F := F) w y A interaction free
  let reserved := torusFirstTreesCombinedActivity (F := F) w y A reserve freeReserve
  have hreserve (p : TorusFirstTreesInput T F) :
      reserved p = ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p := by
    cases p with
    | inl P => rfl
    | inr e =>
      have hw : (rgTorusEdgeWhiteEndpoint e.val).2 = false := by
        simp [rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.val.1.property]
      have hne : e.val.1.val ≠ rgTorusEdgeWhiteEndpoint e.val := by
        intro h
        have hc := congrArg Prod.snd h
        simp [hw, e.val.1.property] at hc
      change (ENNReal.ofReal (Real.exp (2*η)) * free) * _ = _
      simp only [support, torusFirstTreesInputSupport, rgTorusEdgeOrbitSupport, Finset.card_pair hne,
        Nat.cast_ofNat, mul_assoc]
      rw [mul_comm (2 : ℝ) η]
      rfl
  have hrooted : ∀ x, firstTreePatternSeries torusFirstTreesInputSupport reserved k x ≤ Broot :=
    torusFirstTrees_combinedRootedSeries_le_of_interactionRooted F w y hy A ρ hρ hρ₁ hA
      reserve k v hv G δ freeReserve hrow hi
  have hwindow := torusFirstTrees_combinedWindowSeries_le_of_interactionRooted F w y hy A ρ hρ hρ₁ hA
    reserve k v hv G δ freeReserve hrow hi
  have hk (x z : V) : k x z = k z x := congrArg (fun a : ℝ≥0∞ => 2*a)
    (torusFirstTrees_stencilEdge_comm Γ (2*s) (torusFirstStepActualFastPhysicalValue cut.cutoff y) x z)
  have hmono (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T F) :
      firstTreePatternTupleWeight support activity k p ≤
        firstTreePatternTupleWeight support reserved k p := by
    rw [funext hreserve]
    exact torusFirstTrees_tupleWeight_le_sizeReserve support activity k η hη p
  have htuple (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T F) :=
    torusFirstTrees_actualCombinedSiteTuple_le D β hβ ξ hξ hT C cut fatChart
      y hy0 hy1 hy2 s ε c hs hε hc A L hL p out
      (Finset.univ.biUnion fun i => support (p i))
      (fun x hx => by
        obtain ⟨i, _, hi'⟩ := Finset.mem_biUnion.mp hx
        exact ⟨i, hi'⟩) Cg u
  have htuple' (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T F) := htuple r p hdet W B hrep ho
  refine ⟨?_, ?_, ?_⟩
  · intro root
    refine torusFirstTrees_actualMarkedTaylorMass_le_of_tupleBound cut y c (s/2) ε ρ
      (by positivity) hρ out base reserved k hk Broot H hBroot hH hrooted root (hprofile root) ?_
    intro r p
    have h := htuple' r p
    dsimp only at h ⊢
    rw [show 2*(s/2) = s by ring]
    refine ⟨h.1.trans (hmono r p), ?_⟩
    have hleg := h.2 (out.symm root)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hmono r p) bot_le)
    simpa only [Equiv.apply_symm_apply, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero] using hleg
  · unfold torusFirstTreesActualConstantTaylorMass
    rw [torusFirstTrees_constantTaylorMass_eq cut y c ρ hρ out base]
    refine (torusFirstTrees_absoluteConstantSeries_le_of_tupleBound support reserved k _ ?_).trans hwindow
    intro r p
    have h := (htuple' r p).1
    dsimp only at h
    refine le_trans ?_ (le_trans (Finset.single_le_sum (f := fun U : Finset (Fin (2*d)) =>
      ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out p base A U‖ *
        Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst
          ((Finset.univ.biUnion fun i => support (p i)) ∪ U.image out)))) (fun _ _ => bot_le)
      (Finset.mem_univ ∅)) (h.trans (hmono r p)))
    apply ENNReal.ofReal_le_ofReal
    have hlen : 0 ≤ torusFirstTreesQuotientTreeLength Γ Prod.fst
        ((Finset.univ.biUnion fun i => support (p i)) ∪ (∅ : Finset (Fin (2*d))).image out) := by
      apply Real.sInf_nonneg
      rintro _ ⟨S, _, rfl⟩
      apply Finset.sum_nonneg
      intro e _
      induction e using Sym2.inductionOn
      exact Real.sqrt_nonneg _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hs hlen))
      (norm_nonneg (torusFirstTreesActualSiteTupleCoefficient cut y c out p base A ∅))

  · intro root
    have hrooted' : ∀ x, firstTreePatternSeries support
        (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p) k x ≤ Broot := by
      rw [← funext hreserve]
      exact hrooted
    refine (torusFirstTrees_fullFootprintRootedMass_le_of_tupleBound cut y c s η ε ρ out base
      activity k hk Broot H hBroot hH root (hprofile root) hrooted' ?_).1
    intro r p
    have hleg := (htuple' r p).2 (out.symm root)
    simpa only [Equiv.apply_symm_apply, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero] using hleg

end TiltedIsing.Impl.RG

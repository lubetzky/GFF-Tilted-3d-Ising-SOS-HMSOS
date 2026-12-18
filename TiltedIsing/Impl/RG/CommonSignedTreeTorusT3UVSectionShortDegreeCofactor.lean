-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortPhysicalCofactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVProjectedPatchSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteEmission
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchSlots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchWinding
import Mathlib.Tactic

/-! # Short UV cofactors for mixed primitive tuples -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Matrix Transfer Weak51
open scoped InnerProductSpace

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/- On a common short lift, the original marked residual of a native
history has the full product of the owners' projected pressure determinants.
The cofactor removes one more pair than the residual itself. For emitted
degree `d`, the projected pair count leaves `k + d/2 + 1` missing pairs. -/
theorem physicalT3_uvTupleShortCofactor_le_of_projectedStencils_allDegrees
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0)
    {J : Finset (RGTorusEdgeOrbit T)} {k m₀ : ℕ} (h : PhysicalTorusOuterHistory J (k+1) m₀)
    (hdegree : 0 < physicalT3OuterEmittedDegree h)
    (P' : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P' v).support : Set HexVertex))
    (hp : ∀ v, (h.1 v).map id Subtype.val = (P' v).project T (hi v))
    (o : X[T] → HexCoord) (ho : ∀ z, (o z : X[T]) = z)
    (hlift : ∀ v x, x ∈ (P' v).support → o (x.1 : X[T]) = x.1)
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching) (fat : Fin (k+1) → Bool)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η M A₀ : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U W : HexCoord → K) (hU : ∀ a, ‖U a‖ ≤ η/4) (hW : ∀ a, ‖W a‖ ≤ η/4)
    (hplane : ∀ x z, (∑ l : Fin 3, rgBerezinLiquidEdgeWeight w l * G.twist l *
        physicalVacuumNativeSiteImage S O 0 (x + honeycombOffset l) z 0) =
        (if x = z then 1 else 0) + ⟪U x,W z⟫_ℂ) :
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    ((Fintype.card X[T] : ℝ)⁻¹ * ∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card X[T] : ℝ)⁻¹ * ∑ χ : χs, ‖(fun k => kasteleynSymbol w k * symbol k - 1)
      (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable (fun x => ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖) →
    (∑' x, ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖) ≤ M →
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.1)
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) h.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.1))
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let l := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let m := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let tree := h.2.2.1.val
    let hist := h.2.2.2.1.val
    let n := firstTreeRoleCount role .fastBlack - tree.toList.length
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let lift i := o (rgBerezinCoordinateIndex T i)
    let P : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
      fun a k => physicalVacuumNativeSiteImage S O 0 (lift a) (lift k) 0
    let patch v := vacuumPlanarInputPatch L Pmatch (fat v) (P' v)
    let pairs := ∑ v, (patch v).1
    let missing := ∑ v, Fintype.card (patch v).2.2.Residual
    let detMass := ∏ v, ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L Pmatch (fat v) (P' v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w G.twist)).det‖
    ∀ i j : Fin n,
      ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist
        (C.submatrix l m) (P.submatrix l m) j (Pi.single i 1)‖ * detMass ≤
          (Real.exp (2*η*pairs) * (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
            Real.exp (4 * (k + physicalT3OuterEmittedDegree h / 2 + 1 : ℕ)) *
              (4 : ℝ)^(k + physicalT3OuterEmittedDegree h / 2 + 1) := by
  intro symbol χs hSpec hRest hsum hmass label role f l m tree hist n C lift P patch pairs missing detMass i j
  let q := firstTreeRoleCount role .fastBlack
  let patchT v := vacuumFirstChange_projectPatch T L Pmatch (fat v) (P' v) (hi v)
  have hcard : Fintype.card (Σ v, Fin (patch v).1) = pairs := by
    simp [pairs, Fintype.card_sigma]
  let e : Fin pairs ≃ Σ v, Fin (patch v).1 := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨white,black,hwb,hbw,hremoved⟩ :=
    physicalT3_uvProjectedPatch_pairedSlots h P' hi hp o hlift L Pmatch fat
  let eb : Fin q ↪ Fin pairs := white.trans e.symm.toEmbedding
  let ew : Fin q ↪ Fin pairs := black.trans e.symm.toEmbedding
  let b (a : Fin pairs) := (e a).1
  let xB (v : Fin (k+1)) := (patch v).2.2.black
  let xW (v : Fin (k+1)) := (patch v).2.2.white
  let yB (a : Fin pairs) := xB (e a).1 (e a).2
  let yW (a : Fin pairs) := xW (e a).1 (e a).2
  let siteB (a : Fin pairs) := (rgBerezinCoordinateIndex T).symm (yW a : X[T])
  let siteW (a : Fin pairs) := (rgBerezinCoordinateIndex T).symm (yB a : X[T])
  have hsiteB (a : Fin pairs) : (yW a : X[T]) = rgBerezinCoordinateIndex T (siteB a) :=
    ((rgBerezinCoordinateIndex T).apply_symm_apply _).symm
  have hsiteW (a : Fin pairs) : (yB a : X[T]) = rgBerezinCoordinateIndex T (siteW a) :=
    ((rgBerezinCoordinateIndex T).apply_symm_apply _).symm
  have hyw (a : Fin q) : yW (eb a) = lift (l a) := by
    change xW (e (e.symm (white a))).1 (e (e.symm (white a))).2 = _
    rw [e.apply_symm_apply]
    exact (hwb a).2
  have hyb (a : Fin q) : yB (ew a) = lift (m a) := by
    change xB (e (e.symm (black a))).1 (e (e.symm (black a))).2 = _
    rw [e.apply_symm_apply]
    exact (hbw a).2
  have hl : siteB ∘ eb = l := by
    funext a
    apply (rgBerezinCoordinateIndex T).injective
    change rgBerezinCoordinateIndex T (siteB (eb a)) = _
    rw [← hsiteB, hyw]
    exact ho _
  have hm : siteW ∘ ew = m := by
    funext a
    apply (rgBerezinCoordinateIndex T).injective
    change rgBerezinCoordinateIndex T (siteW (ew a)) = _
    rw [← hsiteW, hyb]
    exact ho _
  have hb : b ∘ eb = f.blackVertex := by
    funext a
    change (e (e.symm (white a))).1 = _
    rw [e.apply_symm_apply]
    exact (hwb a).1
  have hw : b ∘ ew = f.whiteVertex := by
    funext a
    change (e (e.symm (black a))).1 = _
    rw [e.apply_symm_apply]
    exact (hbw a).1
  let C₀ := C.submatrix siteB siteW
  let P₀ : Matrix (Fin pairs) (Fin pairs) ℂ := fun a u => physicalVacuumNativeSiteImage S O 0 (yW a) (yB u) 0
  have hC₀ : C₀.submatrix eb ew = C.submatrix l m := by
    change C.submatrix (siteB ∘ eb) (siteW ∘ ew) = _
    rw [hl, hm]
  have hP₀ : P₀.submatrix eb ew = P.submatrix l m := by
    ext a u
    change physicalVacuumNativeSiteImage S O 0 (yW (eb a)) (yB (ew u)) 0 = _
    rw [hyw, hyb]
    rfl
  let bad := Finset.univ.filter (fun a : Fin pairs => ¬(patch (e a).1).2.2.IsInterior (e a).2)
  have hbad : bad.card = missing := vacuumFirstChange_patchResidual_card (fun v => (patch v).2.2) e
  have hcomplete (a : Fin pairs) (ha : a ∉ bad) :
      (patchT (e a).1).patch (e a).2 ≠ none ∧
        ∀ u, ∃ u', (patchT (e a).1).patch u' = (patchT (e a).1).patch (e a).2 ∧
          xW (e a).1 u' = xB (e a).1 (e a).2 + honeycombOffset u := by
    have hint : (patch (e a).1).2.2.IsInterior (e a).2 := by
      by_contra hn
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    have hh := vacuumFirstChange_patchInterior_translate (patch (e a).1).2.2 0 (e a).2 hint
    simpa only [patchT, vacuumFirstChange_projectPatch, xB, xW, add_zero] using hh
  let π := torusFirstStepModeQuotientEquiv T ∘ (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
  have hFourier (a u : Fin pairs) : C₀ a u = torusFirstStepModeGauge G.twist *
      torusFirstStepMovingPeriodicRow T G.twist symbol (π (yW a) - π (yB u)) :=
    physicalVacuumFirstChange_effectiveSite_eq_periodicRow_at_lift G S O w d hd
      hangle hchart hscale hO hinside cut hcut hsep r hr 0 _ _ _ _ (hsiteB a) (hsiteW u)
  obtain ⟨B₀,W₀,hCW,hB₀,hW₀⟩ := physicalVacuumFirstChange_effectiveSite_gram_of_spectralMass
    G S O w d hd hangle hchart hscale hO hinside cut hcut hsep r hr 0 M hM hSpec
  obtain ⟨B₁,W₁,hPW,hB₁,hW₁⟩ := physicalVacuumFirstChange_principalGram_of_latticeMass
    S O 0 yW yB hsum hmass
  have hn : (n-1)+1 = n := by have := i.isLt; omega
  have hn' : (n-1)+1 = q-tree.toList.length := hn
  have hii : (i.cast hn.symm).cast hn' = i := Fin.ext rfl
  have hj : (j.cast hn.symm).cast hn' = j := Fin.ext rfl
  have hbound := physicalField_patchCofactor_of_stencilMass
    S O 0 w hy₀ hy₁ hy₂ patchT e tree b b eb ew (fun _ => rfl) hist hn'
    (i.cast hn.symm) (j.cast hn.symm) xB xW yB (fun _ _ => rfl) (fun _ _ => rfl) bad hcomplete
    hη (Real.sqrt_nonneg M) hA₀ hA₀η U W hU hW hplane C₀ P₀ (B₀ ∘ siteB) (W₀ ∘ siteW)
    B₁ W₁ (fun a u => hCW (siteB a) (siteW u)) hPW (fun a => hB₀ (siteB a))
    (fun u => hW₀ (siteW u)) hB₁ hW₁ hFourier (fun _ _ => rfl) hRest
  rw [hC₀, hP₀, hb, hw, hii, hj, hbad] at hbound
  have htree := wickSpanningTrees_card h.2.2.1.property
  change tree.card + 1 = Fintype.card (Fin (k+1)) at htree
  have hlen : tree.toList.length = k := by
    rw [Finset.length_toList]
    simp only [Fintype.card_fin] at htree
    omega
  have hq : n = q-k := by
    change q - tree.toList.length = q-k
    rw [hlen]
  have hdegreeEq : firstTreeRoleCount role .external = physicalT3OuterEmittedDegree h := rfl
  change 2 * (Fintype.card (Σ v, Fin (patch v).1) - q) = firstTreeRoleCount role .external at hremoved
  rw [hcard, hdegreeEq] at hremoved
  have hborder : pairs - (n - 1) = k + physicalT3OuterEmittedDegree h / 2 + 1 := by
    have := i.isLt
    omega
  simpa only [hborder] using hbound

end TiltedIsing.Impl.RG.Packet3

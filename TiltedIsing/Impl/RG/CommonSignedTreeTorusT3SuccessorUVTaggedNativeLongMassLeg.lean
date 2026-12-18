-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedNativeLongMassGeneral
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleActivity
import Mathlib.Tactic

/-! # The profile and the long mass of the tagged native histories against a general leg

The root profile and the Markov step of the general-degree long mass
(`uvTaggedNative_longMass_le_of_quotientMass_and_incidentCap_allDegrees`) pay the emitting leg of the
pinned slot by the quotient line `vacuumShortSupportLine`. The tuple lemma
`uvTaggedNativeTuple_pinnedHistoryMass_le_of_spectralMass` accepts any function `leg` of the emitting
vertex with values in `ℝ≥0∞`; the statements below keep `leg` in place of the quotient line and bound
the long mass by `exp(-a sqrt(s R))` times the cap of the tuple lemma times `∑' x, leg x`. The proofs
are those of the quotient-line versions with the single comparison of the line to `leg` removed. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The directed root profile of the regular lower tuples of every positive degree is paid by
their reserved absolute history mass. Restricting to the regular tuples preserves each primitive
tuple and each contraction history once; the degree enters only through the weight `t^degree`.
The estimate accepts any choice of the original marked slot. -/
theorem uvNativeTuple_rootProfile_le_of_reservedMass_allDegrees_leg
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (E : Finset CoefficientRgEdge)
    {s sMax a η t : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (ha : 0 ≤ a) (hη : 0 < η)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞) (cap : ℝ≥0∞) :
    let input (k : ℕ) (q : Fin (k+1) → TorusFirstTreesSmallPattern D T) :
        Fin (k+1) → TorusFirstTreesInput T J[T,E] := fun i => .inl (q i).val
    let H k (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]) := {h : UVNativeTupleHistory P // 0 < h.degree}
    let A := Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern D T,
      {h : UVNativeTupleHistory (input k q) // 0 < h.degree}
    let bb k P (h : UVNativeTupleHistory (k := k) P) :=
      physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C (Fin.elim0 : Fin 0 → E)
        (h.assign (n := 1) (fun _ => 0)) Fin.elim0
    let extra (p : TorusFirstTreesInput T J[T,E]) :=
      ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η)) * Real.exp (η * vacuumTorusInputSize p))
    (∀ slot : ∀ k P, (h : H k P) → Fin h.val.degree,
      (∑' k, ∑' P, ∑' h : H k P,
        ((∏ i, extra (P i)) * (ENNReal.ofReal (t^h.val.degree) *
          ENNReal.ofReal (h.val.selectedReserve (a * Real.sqrt s))) * ‖bb k P h.val‖ₑ) *
          leg (h.val.emitter (slot k P h)).2) ≤ cap) →
    ∀ (slot : ∀ j : A, Fin j.2.2.val.degree),
      (∑' j : A, ((ENNReal.ofReal (t^j.2.2.val.degree) * ENNReal.ofReal
        (Real.exp (a * Real.sqrt (s * j.2.2.val.regularLength D hT j.2.1)))) *
        ‖bb j.1 (input j.1 j.2.1) j.2.2.val‖ₑ) *
        leg (j.2.2.val.emitter (slot j)).2) ≤ cap := by
  classical
  intro input H A bb extra hcap slot
  let U := Σ k : ℕ, Σ P : Fin (k+1) → TorusFirstTreesInput T J[T,E], H k P
  let incl (j : A) : U := ⟨j.1, input j.1 j.2.1, j.2.2⟩
  have hinput (k : ℕ) : Function.Injective (input k) := by
    intro q q' h
    funext i
    exact Subtype.ext (Sum.inl.inj (congrFun h i))
  have hincl : Function.Injective incl := by
    rintro ⟨k,q,h⟩ ⟨k',q',h'⟩ he
    have hk : k = k' := congrArg Sigma.fst he
    subst k'
    have he' : (⟨input k q, (incl ⟨k,q,h⟩).2.2⟩ : Σ P, H k P) =
        ⟨input k q', (incl ⟨k,q',h'⟩).2.2⟩ := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    have hp : input k q = input k q' := congrArg Sigma.fst he'
    have hq := hinput _ hp
    subst q'
    have hh := eq_of_heq (Sigma.mk.inj_iff.mp he').2
    have hv : h.val = h'.val := congrArg (fun z : H k (input k q) => z.val) hh
    exact congrArg (fun a => (⟨k,q,a⟩ : A)) (Subtype.ext hv)
  let mark (j : U) : Fin j.2.2.val.degree :=
    if h : ∃ i, incl i = j then
      (congrArg (fun z : U => z.2.2.val.degree) h.choose_spec) ▸ slot h.choose
    else ⟨0, j.2.2.property⟩
  have hmark (j : A) : mark (incl j) = slot j := by
    have h : ∃ i, incl i = incl j := ⟨j,rfl⟩
    have he : h.choose = j := hincl h.choose_spec
    have hcongr (u v : A) (e : u = v) : HEq (slot u) (slot v) := by cases e; rfl
    have hcast {m n : ℕ} (e : m = n) (x : Fin m) : HEq (e ▸ x : Fin n) x := by
      subst n
      rfl
    simp only [mark, dite_eq_left h]
    exact eq_of_heq ((hcast _ _).trans (hcongr _ _ he))
  let mass (j : U) :=
    ((∏ i, extra (j.2.1 i)) * (ENNReal.ofReal (t^j.2.2.val.degree) *
      ENNReal.ofReal (j.2.2.val.selectedReserve (a * Real.sqrt s))) *
      ‖bb j.1 j.2.1 j.2.2.val‖ₑ) *
      leg (j.2.2.val.emitter (mark j)).2
  refine le_trans (b := ∑' j : A, mass (incl j)) ?_ ?_
  · apply ENNReal.tsum_le_tsum
    intro j
    let h := j.2.2.val
    let q := j.2.1
    let ex (i : Fin (j.1+1)) := Real.exp (a^2*sMax/(2*η)) *
      Real.exp (η*(rgTorusPatternSize (q i).val : ℝ))
    have hreserve := ENNReal.ofReal_le_ofReal (h.regularLength_weight_le_of_sizeReserve
      D hT q hs hMax ha hη)
    change ENNReal.ofReal (Real.exp (a * Real.sqrt (s * h.regularLength D hT q))) ≤
      ENNReal.ofReal ((∏ i, ex i) * h.selectedReserve (a*Real.sqrt s)) at hreserve
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ =>
      mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))] at hreserve
    change _ ≤ (∏ i, extra (input j.1 q i)) *
      ENNReal.ofReal (h.selectedReserve (a*Real.sqrt s)) at hreserve
    let emit := (h.emitter (slot j)).2
    change _ ≤ ((∏ i, extra (input j.1 q i)) *
      (ENNReal.ofReal (t^h.degree) * ENNReal.ofReal (h.selectedReserve (a * Real.sqrt s))) *
      ‖bb j.1 (input j.1 q) h‖ₑ) *
      leg (h.emitter (mark (incl j))).2
    rw [hmark]
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hreserve) le_rfl) le_rfl).trans_eq ?_
    ac_rfl
  · refine (ENNReal.tsum_comp_le_tsum_of_injective hincl mass).trans ?_
    rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_sigma']
    exact hcap (fun k P h => mark ⟨k,P,h⟩)

/-- The original regular root profile of every positive degree on a tagged covariance, with one
raw outgoing site fixed. The weight of a history is `t^degree` times the exponential of its regular
length. The endpoint pressure and the quotient line mass pay the full regular lower length before
any receiving factor; `t` enters only the activity reserve `η + 2 t (4e⁴) + 2 v ≤ rate`. -/
theorem uvTaggedNative_rootProfile_le_of_quotientMass_and_incidentCap_allDegrees_leg
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights)
    (hw : cut.cutoff.weights = w) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (E : Finset CoefficientRgEdge)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ M s t sMax a v rate Lfast : ℝ}
    (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsMax : s ≤ sMax) (ha : 0 ≤ a) (hv : 0 < v)
    (hreserve : η + 2*(t*(4 * Real.exp 4)) + 2*v ≤ rate)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞) (δ₀ : ℝ≥0∞) :
    let C := uvTaggedSiteCovariance G S O cut r G.sites z
    let symbol := uvTaggedNativeFastSample G S O z
    let χs := AddChar (HexCoord ⧸ Γ[T]) ℂ
    let δ := ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η))) * δ₀
    let L := ENNReal.ofReal (32 * Real.exp 4 * Lfast)
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ M →
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs,
      ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) *
        symbol χ - 1‖) ≤ A₀ →
    (∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0) →
    (let f (q : HexCoord ⧸ Γ[T]) := (Fintype.card X[T] : ℂ)⁻¹ *
        ∑ χ : χs, symbol χ * χ (-q)
     firstStepTorusWeightedNorm Γ[T] (a * Real.sqrt s) f ≤ Lfast) →
    (∀ x, (∑' p : TorusFirstTreesInput T J[T,E], if x ∈ torusFirstTreesInputSupport p ∧ p.isLeft then
      ENNReal.ofReal (Real.exp (rate * vacuumTorusInputSize p)) *
        ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p)
      else 0) ≤ δ₀) →
    let P (k : ℕ) (q : Fin (k+1) → TorusFirstTreesSmallPattern D T) :
        Fin (k+1) → TorusFirstTreesInput T J[T,E] := fun i => .inl (q i).val
    let A := Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern D T,
      {h : UVNativeTupleHistory (P k q) // 0 < h.degree}
    ∀ (slot : ∀ j : A, Fin j.2.2.val.degree),
      (∑' j : A, ((ENNReal.ofReal (t^j.2.2.val.degree) * ENNReal.ofReal
        (Real.exp (a * Real.sqrt (s * j.2.2.val.regularLength D hT j.2.1)))) *
        ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E)
          (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
        leg (j.2.2.val.emitter (slot j)).2) ≤
        (δ / (1-4*(L*δ/ENNReal.ofReal v))) * ∑' x, leg x := by
  intro C symbol χs δ L hspec hstencil hdet hfast hsite P A slot
  let extra (p : TorusFirstTreesInput T J[T,E]) :=
    ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η)) * Real.exp (η * vacuumTorusInputSize p))
  let activity (p : TorusFirstTreesInput T J[T,E]) :=
    ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p)
  have hactivity := uvNativeTuple_rootedActivity_le_of_incidentCap activity hv.le hreserve δ₀ hsite
    (C := a^2 * sMax / (2*η))
  have hline (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' y, ENNReal.ofReal (4 * Real.exp 4) *
        (2 * vacuumTorusSelectedSupportLine T (a * Real.sqrt s) C x y)) ≤ L := by
    simp only [ENNReal.tsum_mul_left]
    rw [uvTaggedSelectedSupportLine_row_le_of_quotientMass G S O cut r hr hsep z hslow]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hfast (by norm_num))))).trans_eq ?_
    dsimp only [L]
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.exp 4)]
    congr 1
    ring
  have hpin := uvTaggedNativeTuple_pinnedHistoryMass_le_of_spectralMass Q hT G cut S O w hw
    r hr hsep z hslow E chart hy₀ hy₁ hy₂ hη hA₀ hA₀η hM ht hv
    L δ extra leg hspec hstencil hdet hline hactivity
  apply uvNativeTuple_rootProfile_le_of_reservedMass_allDegrees_leg D β ξ hT cut G.twist C E
    hs hsMax ha hη leg _ _ slot
  intro mark
  exact hpin mark

/-- The original regular long mass of every positive degree on a tagged covariance, with one raw
outgoing site fixed. The histories of regular length at least `R` carry the decay
`exp(-a sqrt(s R))` times the cap of the root profile (the cap of the tuple lemma, summed against
the leg); the weight of a history is `t^degree`, `t` entering only the activity reserve
`η + 2 t (4e⁴) + 2 v ≤ rate`. -/
theorem uvTaggedNative_longMass_le_of_quotientMass_and_incidentCap_allDegrees_leg
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights)
    (hw : cut.cutoff.weights = w) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (E : Finset CoefficientRgEdge)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ M s t sMax a v rate Lfast : ℝ}
    (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsMax : s ≤ sMax) (ha : 0 ≤ a) (hv : 0 < v)
    (hreserve : η + 2*(t*(4 * Real.exp 4)) + 2*v ≤ rate)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞) (δ₀ : ℝ≥0∞) (R : ℝ) :
    let C := uvTaggedSiteCovariance G S O cut r G.sites z
    let symbol := uvTaggedNativeFastSample G S O z
    let χs := AddChar (HexCoord ⧸ Γ[T]) ℂ
    let δ := ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η))) * δ₀
    let L := ENNReal.ofReal (32 * Real.exp 4 * Lfast)
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ M →
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs,
      ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) *
        symbol χ - 1‖) ≤ A₀ →
    (∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0) →
    (let f (q : HexCoord ⧸ Γ[T]) := (Fintype.card X[T] : ℂ)⁻¹ *
        ∑ χ : χs, symbol χ * χ (-q)
     firstStepTorusWeightedNorm Γ[T] (a * Real.sqrt s) f ≤ Lfast) →
    (∀ x, (∑' p : TorusFirstTreesInput T J[T,E], if x ∈ torusFirstTreesInputSupport p ∧ p.isLeft then
      ENNReal.ofReal (Real.exp (rate * vacuumTorusInputSize p)) *
        ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p)
      else 0) ≤ δ₀) →
    let P (k : ℕ) (q : Fin (k+1) → TorusFirstTreesSmallPattern D T) :
        Fin (k+1) → TorusFirstTreesInput T J[T,E] := fun i => .inl (q i).val
    let A := Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern D T,
      {h : UVNativeTupleHistory (P k q) // 0 < h.degree}
    ∀ (slot : ∀ j : A, Fin j.2.2.val.degree),
      (∑' j : A, if R ≤ j.2.2.val.regularLength D hT j.2.1 then
        ((ENNReal.ofReal (t^j.2.2.val.degree) *
          ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E)
            (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
          leg (j.2.2.val.emitter (slot j)).2)
        else 0) ≤
        ENNReal.ofReal (Real.exp (-(a * Real.sqrt (s * R)))) *
          ((δ / (1-4*(L*δ/ENNReal.ofReal v))) * ∑' x, leg x) := by
  intro C symbol χs δ L hspec hstencil hdet hfast hsite P A slot
  have hprof := uvTaggedNative_rootProfile_le_of_quotientMass_and_incidentCap_allDegrees_leg Q hT G cut S O
    w hw r hr hsep z hslow E chart hy₀ hy₁ hy₂ hη hA₀ hA₀η hM hs ht hsMax ha hv hreserve leg
    δ₀ hspec hstencil hdet hfast hsite slot
  refine le_trans (uvTuple_long_tsum_le_of_exp_weight _ (fun j : A => j.2.2.val.regularLength D hT j.2.1)
    R ha hs) (mul_le_mul' le_rfl (le_trans (le_of_eq (tsum_congr fun j => ?_)) hprof))
  ac_rfl

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

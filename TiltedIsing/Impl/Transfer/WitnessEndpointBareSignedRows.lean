-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareSignedBBF
import Mathlib.Tactic

/-! # The marked coefficient grouped by its signed BBF word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The marked coefficient in the actual bare-shell signed BBF formula,
grouped by a nonempty ordered quotient word, is exactly the Fourier-scaled
fibre coefficient of the anchored lift. The occurrences remain ordered
and the colour and flavour labels are kept (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessBareSiteCoefficient_fibre_eq_anchoredCoefficient
    {T : RGTorusShape} {n : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra n) (m : ℕ) (hm : 0 < m) (heven : Even m)
    (z : Fin m → JetLeg × Q[torusFirstStepModePeriodLattice T]) :
    let Γ := torusFirstStepModePeriodLattice T
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let vol : ℂ := Fintype.card Q[Γ]
    let sites : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let scale j := if (out j).2 then vol * (f * (sites⁻¹ * (rB : ℂ)⁻¹))
      else vol⁻¹ * (f⁻¹ * (vol * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let I := Σ U : {U : Finset (Fin (2 * n)) // U.card = m}, U.val → Fin 2
    let word (i : I) (j : Fin m) :=
      let u := i.1.val.orderIsoOfFin i.1.property j
      let v := i.2 u
      ((if (out u.val).2 then jetBlackLabel v else jetWhiteLabel v, JetMultiIndex.zero),
        -torusFirstStepModeQuotientEquiv T (out u.val).1)
    (∑ i : WitnessBareSiteWords n, if witnessBareSiteWord out i = List.ofFn z then
      witnessBareSiteCoefficient y rB rW out Y i else 0) =
    ∑ i : I, if word i = z then
      (∏ j : i.1.val, scale j.val) * (monomialBasis n).coord i.1.val Y else 0 := by
  intro Γ rB rW vol sites f scale I word
  let F (U : Finset (Fin (2 * n))) : ℂ := ∑ v : Fin U.card → Fin 2,
    if witnessBareSiteWord out ⟨U, v⟩ = List.ofFn z then
      witnessBareSiteCoefficient y rB rW out Y ⟨U, v⟩ else 0
  have hsupp (U : Finset (Fin (2 * n))) (hU : U.card ≠ m) : F U = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    refine ite_eq_right fun he => ?_
    have hlen := congrArg List.length he
    unfold witnessBareSiteWord at hlen
    split_ifs at hlen
    · exact hU (by simpa only [List.length_ofFn] using hlen)
    · exact hm.ne' (by simpa only [List.length_nil, List.length_ofFn] using hlen.symm)
  rw [Fintype.sum_sigma]
  change (∑ U, F U) = _
  rw [← Finset.sum_filter_of_ne (p := fun U => U.card = m)
      (fun U _ hn => not_not.mp (fun he => hn (hsupp U he))),
    Finset.sum_subtype (p := fun U => U.card = m) _ (fun U => by simp) F]
  dsimp only [I]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  rintro ⟨U, hU⟩ _
  subst m
  let e := (U.orderIsoOfFin (rfl : U.card = U.card)).toEquiv
  rw [← (Equiv.arrowCongr e (Equiv.refl (Fin 2))).sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  have he : Even U.card := heven
  have hword :
      witnessBareSiteWord out ⟨U, v⟩ =
        List.ofFn (word ⟨⟨U, rfl⟩, (Equiv.arrowCongr e (Equiv.refl (Fin 2))) v⟩) := by
    unfold witnessBareSiteWord
    rw [ite_eq_left he]
    apply congrArg List.ofFn
    funext j
    have hv : ((Equiv.arrowCongr e (Equiv.refl (Fin 2))) v) (e j) = v j := by simp
    change ((if (out (e j).val).2 then jetBlackLabel (v j) else jetWhiteLabel (v j),
        JetMultiIndex.zero), -torusFirstStepModeQuotientEquiv T (out (e j).val).1) = _
    dsimp only [word]
    rw [show (U.orderIsoOfFin (rfl : U.card = U.card)) j = e j from rfl, hv]
  dsimp only [F]
  simp only [hword, List.ofFn_inj]
  apply congrArg (fun k : ℂ =>
    if word ⟨⟨U, rfl⟩, (Equiv.arrowCongr e (Equiv.refl (Fin 2))) v⟩ = z then k else 0)
  unfold witnessBareSiteCoefficient
  change (monomialBasis n).coord U Y * (∏ j, scale (e j).val) =
    (∏ j : U, scale j.val) * (monomialBasis n).coord U Y
  rw [Equiv.prod_comp e (fun j : U => scale j.val), mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- The actual signed BBF insertion coefficients of positive degree are
periodizations of anchored rows. The budget also includes the initial
scalar coefficient, which has empty support (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareSignedRows_of_anchoredNorm
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (r : HexCoord)
    (hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2 * n) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (a c₀ c₁ κ ℓ s : ℝ) (hc₁ : 0 ≤ c₁) (hc : 2 * c₁ ≤ c₀)
    (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 < s)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a) :
    let Γ := torusFirstStepModePeriodLattice T
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let R := torusFirstStepModeCoordinates
    let X (l : Fin (2 * n)) := Fin (l.val + 1) → JetLeg × HexCoord
    let project (l : Fin (2 * n)) (v : X l) :=
      fun j => ((v j).1, ((v j).2 : Q[Γ]))
    let W (pivot : (l : Fin (2 * n)) → Fin (l.val + 1)) (l : Fin (2 * n)) (v : X l) :=
      (s ^ 2)⁻¹ * (jetPositionWeight (κ + ℓ) s (fun j => (v j).2 - (v (pivot l)).2) *
        jetKernelOneStepLineWeight κ s (-R r - (v (pivot l)).2))
    ∃ row : (l : Fin (2 * n)) → X l → ℂ,
      (∀ l, Even (l.val + 1) → ∀ z,
        HasSum (fun v : {v : X l // project l v = z} => row l v.val)
          (∑ i : WitnessBareSiteWords n, if witnessBareSiteWord out i = List.ofFn z then
            witnessBareSiteCoefficient y rB rW out Y i else 0) ∧
        Summable (fun v : {v : X l // project l v = z} => ‖row l v.val‖)) ∧
      ∀ pivot, (∀ l, Summable (fun v => W pivot l v * ‖row l v‖)) ∧
        ‖(monomialBasis n).coord ∅ Y‖ + ∑ l : Fin (2 * n), (s ^ 2 * c₁ ^ (l.val + 1)) *
          (∑' v, W pivot l v * ‖row l v‖) ≤ singleInsertionNorm out a c₀ x Y := by
  intro Γ rB rW R X project W
  obtain ⟨_, _, _, _, _, row, hrow, hmass, _⟩ :=
    witnessEndpoint_causalGridLiftedAtoms_of_anchoredNorm y cut out grid p Y hY x r hr base hbase
      a c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs ha
  refine ⟨row, ?_, hmass⟩
  intro l heven z
  rw [witnessBareSiteCoefficient_fibre_eq_anchoredCoefficient y cut out Y
    (l.val + 1) (Nat.zero_lt_succ _) heven z]
  exact hrow l z

end TiltedIsing.Impl.Transfer

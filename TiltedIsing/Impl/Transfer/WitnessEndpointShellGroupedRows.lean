-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointShellRowMass
import Mathlib.Tactic

/-! # Complete-degree rows for the lifted insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

private noncomputable def nonemptySupportsBySize (n : ℕ) :
    (Σ k : Fin n, {S : Finset (Fin n) // S.card = k.val + 1}) ≃
      {S : Finset (Fin n) // S.Nonempty} :=
  Equiv.ofBijective
    (fun ⟨k, S⟩ => ⟨S.val, Finset.card_pos.mp (by rw [S.property]; omega)⟩)
    ⟨by
      rintro ⟨k, S⟩ ⟨l, T⟩ he
      have hST : S.val = T.val := congrArg Subtype.val he
      have hkl : k = l := Fin.ext (by
        have hS := S.property
        have hT := T.property
        rw [hST] at hS
        omega)
      subst l
      exact congrArg (Sigma.mk k) (Subtype.ext hST),
    by
      intro S
      have hpos := Finset.card_pos.mpr S.property
      have hle : S.val.card ≤ n := S.val.card_le_univ.trans_eq (Fintype.card_fin n)
      let k : Fin n := ⟨S.val.card - 1, by omega⟩
      exact ⟨⟨k, ⟨S.val, by dsimp [k]; omega⟩⟩, Subtype.ext rfl⟩⟩

private theorem positionWeight_cast (κ s : ℝ) {n m : ℕ} (h : n = m)
    (v : Fin m → ℤ × ℤ) :
    jetPositionWeight κ s (v ∘ finCongr h) = jetPositionWeight κ s v := by
  subst m
  rfl

private theorem groupedAtomMass_eq (n : ℕ)
    (lift : ∀ S : Finset (Fin n), S → ℤ × ℤ)
    (amp : ∀ S : Finset (Fin n), (S → Fin 2) → ℂ)
    (pivot : (k : Fin n) → Fin (k.val + 1)) (x : ℤ × ℤ) (κ ℓ s c : ℝ) (hs : 0 < s) :
    let _E := nonemptySupportsBySize n
    let pick (S : {S : Finset (Fin n) // S.Nonempty}) : S.val :=
      let k : Fin n := ⟨S.val.card - 1, by
        have hp := Finset.card_pos.mpr S.property
        have hn := S.val.card_le_univ.trans_eq (Fintype.card_fin n)
        omega⟩
      S.val.orderIsoOfFin (by
        have hp := Finset.card_pos.mpr S.property
        dsimp [k]
        omega) (pivot k)
    (∑ k : Fin n, (s ^ 2 * c ^ (k.val + 1)) *
      ∑ i : Σ S : {S : Finset (Fin n) // S.card = k.val + 1}, S.val → Fin 2,
        let v (j : Fin (k.val + 1)) := lift i.1.val (i.1.val.orderIsoOfFin i.1.property j)
        ((s ^ 2)⁻¹ * (jetPositionWeight (κ + ℓ) s (fun j => v j - v (pivot k)) *
          jetKernelOneStepLineWeight κ s (x - v (pivot k)))) * ‖amp i.1.val i.2‖) =
      ∑ S : {S : Finset (Fin n) // S.Nonempty}, ∑ ω : S.val → Fin 2,
        ‖amp S.val ω‖ * c ^ S.val.card *
          (jetPositionWeight (κ + ℓ) s (fun j : Fin S.val.card =>
            lift S.val (S.val.orderIsoOfFin rfl j) - lift S.val (pick S)) *
            jetKernelOneStepLineWeight κ s (x - lift S.val (pick S))) := by
  intro E pick
  have hpick (k : Fin n) (S : {S : Finset (Fin n) // S.card = k.val + 1}) :
      pick (E ⟨k, S⟩) = S.val.orderIsoOfFin S.property (pivot k) := by
    have hk : (⟨(E ⟨k, S⟩).val.card - 1, by
        change S.val.card - 1 < n
        have hS := S.property
        omega⟩ : Fin n) = k := Fin.ext (by change S.val.card - 1 = k.val; rw [S.property]; omega)
    have hidx := congrArg (fun i => (pivot i).val) hk
    apply Subtype.ext
    simp only [pick, Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    exact getElem_congr_idx (c := S.val.sort) hidx
  rw [← E.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro ω _
  have hcard : (E ⟨k, S⟩).val.card = k.val + 1 := S.property
  have hpiv := hpick k S
  let v : Fin (k.val + 1) → ℤ × ℤ := fun j =>
    lift S.val (S.val.orderIsoOfFin S.property j)
  have hw : jetPositionWeight (κ + ℓ) s (fun j => v j - v (pivot k)) =
      jetPositionWeight (κ + ℓ) s (fun j : Fin S.val.card =>
        lift S.val (S.val.orderIsoOfFin rfl j) - v (pivot k)) :=
    (positionWeight_cast (κ + ℓ) s S.property _).symm
  change (s ^ 2 * c ^ (k.val + 1)) *
      ((s ^ 2)⁻¹ * (jetPositionWeight (κ + ℓ) s (fun j => v j - v (pivot k)) *
        jetKernelOneStepLineWeight κ s (x - v (pivot k))) * ‖amp S.val ω‖) =
    ‖amp S.val ω‖ * c ^ (E ⟨k, S⟩).val.card *
      (jetPositionWeight (κ + ℓ) s (fun j : Fin S.val.card =>
        lift S.val (S.val.orderIsoOfFin rfl j) - lift S.val (pick (E ⟨k, S⟩))) *
        jetKernelOneStepLineWeight κ s (x - lift S.val (pick (E ⟨k, S⟩))))
  rw [hcard, hpiv, hw]
  field_simp [hs.ne']
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Group anchored lifted atoms into complete ordered rows with the same
common mass bound and the given quotient coefficients. -/
theorem witnessEndpoint_groupedRows_of_atoms
    (Γ : AddSubgroup (ℤ × ℤ)) (n : ℕ)
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (label : Fin n → Fin 2 → JetLeg) (site : Fin n → (ℤ × ℤ) ⧸ Γ)
    (base : Fin n → ℤ × ℤ) (anchor : ℤ × ℤ) (κ ℓ s c₁ budget : ℝ)
    (hs : 0 < s) (hc₁ : 0 ≤ c₁)
    (lift : ∀ S : Finset (Fin n), S → ℤ × ℤ)
    (amp : ∀ S : Finset (Fin n), (S → Fin 2) → ℂ) (coeff : Finset (Fin n) → ℂ)
    (hproj : ∀ S j, (lift S j : (ℤ × ℤ) ⧸ Γ) = site j.val)
    (hcoeff : ∀ (S : Finset (Fin n)) (ω : S → Fin 2), (∏ j : S, witnessEndpointFlavourPhase p θ
      (label j.val (ω j)) (lift S j - base j.val)) * amp S ω = coeff S) :
    let I (k : Fin n) := Σ S : {S : Finset (Fin n) // S.card = k.val + 1},
      S.val → Fin 2
    let slot (k : Fin n) (i : I k) (j : Fin (k.val + 1)) :=
      i.1.val.orderIsoOfFin i.1.property j
    let qword (k : Fin n) (i : I k) (j : Fin (k.val + 1)) :=
      (label (slot k i j).val (i.2 (slot k i j)), site (slot k i j).val)
    let X (k : Fin n) := Fin (k.val + 1) → JetLeg × (ℤ × ℤ)
    let project (k : Fin n) (v : X k) := fun j => ((v j).1, ((v j).2 : (ℤ × ℤ) ⧸ Γ))
    let W (pivot : (k : Fin n) → Fin (k.val + 1)) (k : Fin n) (v : X k) := (s ^ 2)⁻¹ *
      (jetPositionWeight (κ + ℓ) s (fun j => (v j).2 - (v (pivot k)).2) *
        jetKernelOneStepLineWeight κ s (anchor - (v (pivot k)).2))
    (∀ pick : ∀ S : {S : Finset (Fin n) // S.Nonempty}, S.val,
      (∑ S : {S : Finset (Fin n) // S.Nonempty}, ∑ ω : S.val → Fin 2,
        ‖amp S.val ω‖ * c₁ ^ S.val.card *
          (jetPositionWeight (κ + ℓ) s (fun j =>
            lift S.val (S.val.orderIsoOfFin rfl j) - lift S.val (pick S)) *
          jetKernelOneStepLineWeight κ s (anchor - lift S.val (pick S)))) ≤ budget) →
    ∃ row : (k : Fin n) → X k → ℂ,
      (∀ k z, HasSum (fun v : {v : X k // project k v = z} => row k v.val)
          (∑ i : I k, if qword k i = z then coeff i.1.val else 0) ∧
        Summable (fun v : {v : X k // project k v = z} => ‖row k v.val‖)) ∧
      ∀ pivot, (∀ k, Summable (fun v => W pivot k v * ‖row k v‖)) ∧
        (∑ k : Fin n, (s ^ 2 * c₁ ^ (k.val + 1)) *
          (∑' v, W pivot k v * ‖row k v‖) ≤ budget) := by
  intro I slot qword X project W hmass
  let lab k (i : I k) j := label (slot k i j).val (i.2 (slot k i j))
  let loc k (i : I k) j := lift i.1.val (slot k i j)
  let atom k (i : I k) : X k := fun j => (lab k i j, loc k i j)
  let phase k (i : I k) (v : X k) := ∏ j,
    witnessEndpointFlavourPhase p θ (lab k i j) ((v j).2 - base (slot k i j).val)
  let row k (v : X k) := ∑ i : I k, phase k i v * @ite ℂ (v = atom k i) (Classical.propDecidable _) (amp i.1.val i.2) 0
  have hrow (pivot : (k : Fin n) → Fin (k.val + 1)) (k : Fin n) :=
    witnessEndpoint_shellRow_of_orderedAtoms Γ p θ hθ (lab k)
      (fun i j => base (slot k i j).val) (loc k)
      (fun i => amp i.1.val i.2) (fun i => coeff i.1.val)
      (fun i => by
        change phase k i (atom k i) * amp i.1.val i.2 = coeff i.1.val
        rw [show phase k i (atom k i) =
            ∏ j : i.1.val, witnessEndpointFlavourPhase p θ
              (label j.val (i.2 j)) (lift i.1.val j - base j.val) by
          exact Equiv.prod_comp (i.1.val.orderIsoOfFin i.1.property).toEquiv
            (fun j : i.1.val => witnessEndpointFlavourPhase p θ
              (label j.val (i.2 j)) (lift i.1.val j - base j.val))]
        exact hcoeff i.1.val i.2)
      (pivot k) anchor κ ℓ s
  have hword k (i : I k) : project k (atom k i) = qword k i := by
    funext j
    exact Prod.ext rfl (hproj i.1.val (slot k i j))
  refine ⟨row, ?_, ?_⟩
  · intro k z
    have hz := (hrow (fun i => ⟨0, Nat.zero_lt_succ i.val⟩) k).1 z
    change HasSum (fun v : {v : X k // project k v = z} => row k v.val)
      (∑ i : I k, if project k (atom k i) = z then coeff i.1.val else 0) ∧
        Summable (fun v : {v : X k // project k v = z} => ‖row k v.val‖) at hz
    simpa only [hword] using hz
  intro pivot
  refine ⟨fun k => (hrow pivot k).2.1, ?_⟩
  refine (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (hrow pivot k).2.2 (by positivity)).trans ?_
  have he := groupedAtomMass_eq n lift amp pivot anchor κ ℓ s c₁ hs
  change (∑ k : Fin n, (s ^ 2 * c₁ ^ (k.val + 1)) *
    ∑ i : I k, W pivot k (atom k i) * ‖amp i.1.val i.2‖) = _ at he
  rw [he]
  exact hmass _

set_option backward.isDefEq.respectTransparency false in
/-- Group the same lifted atoms by complete degree and sum their
absolute row norms over degrees with one common budget. The quotient
rows keep the physical support coefficients and the original slot
order. One row family works for every pivot choice. The coefficient
at the empty support is kept separately
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_shellGroupedRows_of_anchoredNorm
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (r : HexCoord)
    (hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2*d) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (Q : Algebra d) (a c₀ c₁ κ ℓ s : ℝ)
    (hc₁ : 0 ≤ c₁) (hc : 2 * c₁ ≤ c₀) (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 < s)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a) :
    let Γ := torusFirstStepModePeriodLattice T
    let e := torusFirstStepModeQuotientEquiv T
    let R := torusFirstStepModeCoordinates
    let label (j : Fin (2*d)) (ω : Fin 2) : JetLeg :=
      (if (out j).2 then jetWhiteLabel ω else jetBlackLabel ω, JetMultiIndex.zero)
    let coeff := fun S => (monomialBasis d).coord S Q
    let I (k : Fin (2*d)) := Σ S : {S : Finset (Fin (2*d)) // S.card = k.val + 1},
      S.val → Fin 2
    let slot (k : Fin (2*d)) (i : I k) (j : Fin (k.val + 1)) :=
      i.1.val.orderIsoOfFin i.1.property j
    let qword (k : Fin (2*d)) (i : I k) (j : Fin (k.val + 1)) :=
      (label (slot k i j).val (i.2 (slot k i j)), e (out (slot k i j).val).1)
    let X (k : Fin (2*d)) := Fin (k.val + 1) → JetLeg × (ℤ × ℤ)
    let project (k : Fin (2*d)) (v : X k) := fun j => ((v j).1, ((v j).2 : (ℤ × ℤ) ⧸ Γ))
    let W (pivot : (k : Fin (2*d)) → Fin (k.val + 1)) (k : Fin (2*d)) (v : X k) := (s ^ 2)⁻¹ *
      (jetPositionWeight (κ + ℓ) s (fun j => (v j).2 - (v (pivot k)).2) *
        jetKernelOneStepLineWeight κ s (R r - (v (pivot k)).2))
    ∃ row : (k : Fin (2*d)) → X k → ℂ,
      (∀ k z, HasSum (fun v : {v : X k // project k v = z} => row k v.val)
          (∑ i : I k, if qword k i = z then coeff i.1.val else 0) ∧
        Summable (fun v : {v : X k // project k v = z} => ‖row k v.val‖)) ∧
      ∀ pivot, (∀ k, Summable (fun v => W pivot k v * ‖row k v‖)) ∧
        ‖coeff ∅‖ + ∑ k : Fin (2*d), (s ^ 2 * c₁ ^ (k.val + 1)) *
          (∑' v, W pivot k v * ‖row k v‖) ≤ singleInsertionNorm out a c₀ x Q := by
  intro Γ e R label coeff I slot qword X project W
  obtain ⟨lift, amp, hproj, hcoeff, hmass⟩ :=
    witnessEndpoint_modeShellAtoms_of_anchoredNorm out x r hr base hbase p θ hθ
      Q a c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs.le ha
  obtain ⟨row, hrow, hmassRow⟩ :=
    witnessEndpoint_groupedRows_of_atoms Γ (2*d) p θ hθ label (fun j => e (out j).1) (R ∘ base) (R r)
      κ ℓ s c₁ (singleInsertionNorm out a c₀ x Q - ‖coeff ∅‖) hs hc₁ lift amp coeff hproj hcoeff
      (fun pick => le_sub_iff_add_le.mpr (by simpa only [add_comm] using hmass pick))
  refine ⟨row, hrow, fun pivot => ⟨(hmassRow pivot).1, ?_⟩⟩
  rw [add_comm ‖coeff ∅‖]
  exact le_sub_iff_add_le.mp (hmassRow pivot).2

end TiltedIsing.Impl.Transfer

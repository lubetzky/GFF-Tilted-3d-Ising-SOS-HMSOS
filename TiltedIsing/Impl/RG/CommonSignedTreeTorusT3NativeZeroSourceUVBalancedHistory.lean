-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageCoordinateAssembly
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVHistoryEquiv
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularCumulantMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
import Mathlib.Tactic

/-! # The complete fully integrated history carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix

private noncomputable def vacuum_fixedChoiceEquiv
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (a : GaussianOccurrenceFamily V N) (colour : Fin N → Bool)
    (P : TorusFirstStepBBFChoice colour) (hP : P.val = Finset.univ) :
    let role := firstTreeChoiceRole colour P.val
    let g := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role P.property)
    (Σ S : {S // S ∈ wickSpanningTrees (V := V)},
      {h // h ∈ compatibleContractionHistories S.val.toList g.blackVertex g.whiteVertex}) ≃
      TorusFirstStepBBFCoordinateIndex (d := 0) a colour := by
  classical
  intro role g
  let ht := vacuumPlanar_fullChoice_externalCount colour P.val hP
  let out (j : Fin (firstTreeRoleCount role .external)) : Fin (2*0) :=
    Fin.elim0 (Fin.cast ht j)
  let I := Σ S : {S // S ∈ wickSpanningTrees (V := V)},
    {h // h ∈ compatibleContractionHistories S.val.toList g.blackVertex g.whiteVertex}
  let f (h : I) : TorusFirstStepBBFCoordinateIndex (d := 0) a colour :=
    ⟨P, h.1, h.2, out⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨S,h⟩ ⟨S',h'⟩ he
    have hRest := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    obtain ⟨rfl, hPair⟩ := Sigma.mk.inj_iff.mp hRest
    exact congrArg (Sigma.mk S) (congrArg Prod.fst (eq_of_heq hPair))
  · rintro ⟨c,S,h,out'⟩
    have he : c = P := Subtype.ext
      ((vacuumPlanar_bbfVacuumChoice_eq_univ
        (⟨c,S,h,out'⟩ : TorusFirstStepBBFCoordinateIndex (d := 0) a colour)).trans hP.symm)
    subst c
    have hOut : out = out' := by
      funext j
      exact Fin.elim0 (out j)
    subst out'
    exact ⟨⟨S,h⟩, rfl⟩

private theorem vacuum_coordinate_eq_BBF
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (j : GaussianOccurrenceFamily V (q+q+t))
    (Q : Matrix (Fin q) (Fin q) ℂ) (S : Finset (ForestPair V))
    (h : ContractionHistory q S.toList.length)
    (ext : Fin t → GeneratorSpace 0) (out : Fin t → Fin (2*0)) (hz : t = 0) :
    torusFirstStepBBFCoordinateSummand j Q ext ∅ S h out =
      outerBBFProduct S j.blackVertex j.whiteVertex h
        (j.wickSign * (contractionHistorySign h : ℂ)) (fun _ : Fin 0 => 1) Q := by
  unfold torusFirstStepBBFCoordinateSummand outerBBFProduct outerResidualIntegral
  rw [mul_assoc (_ * _ * _ * _), vacuumPlanar_exteriorFactor_eq_one ext out hz,
    Fin.prod_univ_zero, mul_one, mul_one]

/-- The ordered selected lines of a vacuum history, in its original
occurrence labels rather than in the grouped colour labels. -/
@[expose] noncomputable def physicalT3NativeUVSelectedOccurrences
    {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    {a : GaussianOccurrenceFamily V n} {c : Fin n → Bool}
    (h : TorusFirstStepBBFCoordinateIndex (d := 0) a c) : List (Fin n × Fin n) :=
  let role := firstTreeChoiceRole c h.1.val
  let b := firstTreeRoleBlackSlot role h.1.property
  let w := firstTreeRoleWhiteSlot role h.1.property
  let i := h.2.2.1.val
  List.zipWith (fun j l => (b j, w l)) (contractionHistoryBlack i) (contractionHistoryWhite i)

/-- A matched fully integrated occurrence ordering gives a bijection of
the complete vacuum index, including every compatible history on every
forest. It preserves the order of the selected lines and each signed
degree-zero coordinate on the matched covariance blocks. -/
theorem physicalT3_nativeUVBalancedHistoriesEquiv_of_colourBlocks
    {V : Type*} [Fintype V] [LinearOrder V] {n m : ℕ}
    (a : GaussianOccurrenceFamily V n) (A : GaussianOccurrenceFamily V m)
    (c : Fin n → Bool) (c' : Fin m → Bool)
    (C : Matrix (Fin n) (Fin n) ℂ) (C' : Matrix (Fin m) (Fin m) ℂ)
    (P : TorusFirstStepBBFChoice c) (P' : TorusFirstStepBBFChoice c')
    (hP : P.val = Finset.univ) (hP' : P'.val = Finset.univ) :
    let r := firstTreeChoiceRole c P.val
    let r' := firstTreeChoiceRole c' P'.val
    let g := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum r P.property)
    let g' := firstTreeOccurrenceRelabel A (firstTreeBalancedRoleEnum r' P'.property)
    let G := C.submatrix (firstTreeRoleBlackSlot r P.property) (firstTreeRoleWhiteSlot r P.property)
    let G' := C'.submatrix (firstTreeRoleBlackSlot r' P'.property) (firstTreeRoleWhiteSlot r' P'.property)
    ∀ (E₀ : Fin n ≃ Fin m)
      (B W : Fin (firstTreeRoleCount r .fastBlack) ≃ Fin (firstTreeRoleCount r' .fastBlack)),
      (∀ j, E₀ (firstTreeRoleBlackSlot r P.property j) = firstTreeRoleBlackSlot r' P'.property (B j)) →
      (∀ j, E₀ (firstTreeRoleWhiteSlot r P.property j) = firstTreeRoleWhiteSlot r' P'.property (W j)) →
      g.blackVertex = g'.blackVertex ∘ B →
      g.whiteVertex = g'.whiteVertex ∘ W →
      G = G'.submatrix B W →
      (let hc : firstTreeRoleCount r .fastBlack = firstTreeRoleCount r' .fastBlack := by
        simpa only [Fintype.card_fin] using Fintype.card_congr B
       g.wickSign * ((Equiv.Perm.sign (B.trans (finCongr hc.symm)) : ℂ) *
         (Equiv.Perm.sign (W.trans (finCongr hc.symm)) : ℂ)) = g'.wickSign) →
      ∃ e : TorusFirstStepBBFCoordinateIndex (d := 0) a c ≃
          TorusFirstStepBBFCoordinateIndex (d := 0) A c',
        ∀ h,
          (e h).2.1 = h.2.1 ∧
          (torusFirstStepBBFCoordinateEntry C a c id id (fun _ => 0) ∅ h =
            torusFirstStepBBFCoordinateEntry C' A c' id id (fun _ => 0) ∅ (e h)) ∧
          physicalT3NativeUVSelectedOccurrences (e h) =
            (physicalT3NativeUVSelectedOccurrences h).map fun z => (E₀ z.1, E₀ z.2) := by
  classical
  intro r r' g g' G G' E₀ B W hB hW hb hw hC hSign
  let E := vacuum_fixedChoiceEquiv a c P hP
  let E' := vacuum_fixedChoiceEquiv A c' P' hP'
  let Forest := {S : Finset (ForestPair V) // S ∈ wickSpanningTrees}
  have data (S : Forest) := physicalT3_nativeUVHistoryEquiv_BBF S.val B W g'.blackVertex
    g'.whiteVertex G' g.wickSign g'.wickSign (fun _ : Fin 0 => 1) hSign
  let f (S : Forest) := (data S).choose
  have hCompat (S : Forest) (h : ContractionHistory (firstTreeRoleCount r .fastBlack)
      S.val.toList.length) :
      h ∈ compatibleContractionHistories S.val.toList g.blackVertex g.whiteVertex ↔
        f S h ∈ compatibleContractionHistories S.val.toList g'.blackVertex g'.whiteVertex := by
    rw [hb, hw]
    simpa only [compatibleContractionHistories, Finset.mem_filter, Finset.mem_univ, true_and] using
      ((data S).choose_spec h).2.2.1
  have hBBF (S : Forest) (h : ContractionHistory (firstTreeRoleCount r .fastBlack)
      S.val.toList.length) :
      outerBBFProduct S.val g.blackVertex g.whiteVertex h
          (g.wickSign * (contractionHistorySign h : ℂ)) (fun _ : Fin 0 => 1) G =
        outerBBFProduct S.val g'.blackVertex g'.whiteVertex (f S h)
          (g'.wickSign * (contractionHistorySign (f S h) : ℂ)) (fun _ : Fin 0 => 1) G' := by
    rw [hb, hw, hC]
    exact ((data S).choose_spec h).2.2.2
  let K := Equiv.sigmaCongrRight fun S => Equiv.subtypeEquiv (f S) (hCompat S)
  let e := E.symm.trans (K.trans E')
  refine ⟨e, ?_⟩
  intro h
  obtain ⟨i, rfl⟩ := E.surjective h
  have he : e (E i) = E' (K i) := by simp [e]
  rw [he]
  refine ⟨rfl, ?_, ?_⟩
  · have ht := vacuumPlanar_fullChoice_externalCount c P.val hP
    have ht' := vacuumPlanar_fullChoice_externalCount c' P'.val hP'
    let i₀ := i.2.val
    let i₁ := f i.1 i₀
    unfold torusFirstStepBBFCoordinateEntry
    change torusFirstStepBBFCoordinateSummand g G _ ∅ i.1.val i₀ _ =
      torusFirstStepBBFCoordinateSummand g' G' _ ∅ i.1.val i₁ _
    calc
      _ = outerBBFProduct i.1.val g.blackVertex g.whiteVertex i₀
          (g.wickSign * (contractionHistorySign i₀ : ℂ)) (fun _ : Fin 0 => 1) G :=
        vacuum_coordinate_eq_BBF g G i.1.val i₀ _ _ ht
      _ = outerBBFProduct i.1.val g'.blackVertex g'.whiteVertex i₁
          (g'.wickSign * (contractionHistorySign i₁ : ℂ)) (fun _ : Fin 0 => 1) G' := hBBF i.1 i₀
      _ = _ := (vacuum_coordinate_eq_BBF g' G' i.1.val i₁ _ _ ht').symm
  · let i₀ := i.2.val
    let i₁ := f i.1 i₀
    let b := firstTreeRoleBlackSlot r P.property
    let w := firstTreeRoleWhiteSlot r P.property
    let b' := firstTreeRoleBlackSlot r' P'.property
    let w' := firstTreeRoleWhiteSlot r' P'.property
    change List.zipWith (fun j l => (b' j, w' l)) (contractionHistoryBlack i₁)
        (contractionHistoryWhite i₁) =
      (List.zipWith (fun j l => (b j, w l)) (contractionHistoryBlack i₀)
        (contractionHistoryWhite i₀)).map (fun z => (E₀ z.1, E₀ z.2))
    obtain ⟨hBlack, hWhite, _⟩ := (data i.1).choose_spec i₀
    rw [hBlack, hWhite, List.zipWith_map, List.map_zipWith]
    apply congrArg (fun F => List.zipWith F (contractionHistoryBlack i₀) (contractionHistoryWhite i₀))
    funext j l
    exact Prod.ext (hB j).symm (hW l).symm

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairedCoordinates
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairedTable
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopExternalColors
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopExternalProbeColors
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopSigns
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopKineticPermutation
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSingleCross
import Mathlib.Tactic

/-! # Parity and translation in each expanded two-plaquette pairing -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private theorem cornerSign_residue (a b : Position) (h : paritySite a = paritySite b)
    (γ : Fin 4) : planeTopCornerSign a γ = planeTopCornerSign b γ := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change a.1 % 2 = b.1 % 2 at h₁
  change a.2 % 2 = b.2 % 2 at h₂
  fin_cases γ <;> simp only [planeTopCornerSign, cornerSign, signBit, Fin.val_zero,
    Int.add_emod a.1 a.2 2, Int.add_emod b.1 b.2 2, h₁, h₂] <;> rfl

private theorem pairPosition_residue (t : Position) (i : Fin 8) :
    paritySite (planeTopPairPosition t i) =
      paritySite (planeTopPairPosition (paritySite t) i) := by
  dsimp only [planeTopPairPosition]
  split_ifs
  · rfl
  · apply Prod.ext <;>
      simp only [paritySite, Prod.fst_add, Prod.snd_add, Int.add_emod _ _ 2,
        Int.emod_emod]

/-- The external coefficient depends on the relative translation
only through the two lattice parities. -/
private theorem planeTopPairExternal_residue (e : Fin 4 → Fin 8) (t : Position) :
    planeTopPairExternal e t = planeTopPairExternal e (paritySite t) := by
  unfold planeTopPairExternal
  rw [planeTopQuarticColorEnumeration_det, planeTopQuarticColorEnumeration_det]
  congr 1
  apply congrArg Matrix.det
  ext γ i
  exact cornerSign_residue _ _ (pairPosition_residue t (e i)) γ

private theorem paritySite_plaquetteOffset (r : Fin 4) :
    paritySite (plaquetteOffset r) = plaquetteOffset r := by
  fin_cases r <;> decide

private theorem sum_plaquette_residues {M : Type*} [AddCommMonoid M]
    (t : Position) (f : Position → M) :
    (∑ r : Fin 4, if paritySite t = plaquetteOffset r then f (plaquetteOffset r) else 0) =
      f (paritySite t) := by
  have h₁ : t.1 % 2 = 0 ∨ t.1 % 2 = 1 := by omega
  have h₂ : t.2 % 2 = 0 ∨ t.2 % 2 = 1 := by omega
  rw [Fin.sum_univ_four]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    simp only [paritySite, h₁, h₂, plaquetteOffset, e₁, e₂, Matrix.cons_val_zero,
      Matrix.cons_val_succ] <;> norm_num

private theorem parity_translate_iff (x a r : Position) (hr : paritySite r = r) :
    paritySite (x + a) = r ↔ paritySite x = paritySite (r - a) := by
  have hr₁ := congrArg Prod.fst hr
  have hr₂ := congrArg Prod.snd hr
  change r.1 % 2 = r.1 at hr₁
  change r.2 % 2 = r.2 at hr₂
  rcases r with ⟨r₁, r₂⟩
  simp only [paritySite, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h <;> constructor <;> omega

private theorem canonicalCorrelation_tsum_eq (r a b : Position) :
    (∑' x, planeTopCorrelationTerm (paritySite (r - a)) (b - a) x) =
      ∑' x, planeTopCorrelationTerm (canonicalCorrelation r a b).1
        (canonicalCorrelation r a b).2 x := by
  dsimp only [canonicalCorrelation]
  split_ifs
  · rfl
  · have hp₁ : 0 ≤ (paritySite (r - a)).1 ∧ (paritySite (r - a)).1 < 2 := by
      change 0 ≤ (r - a).1 % 2 ∧ (r - a).1 % 2 < 2
      omega
    have hp₂ : 0 ≤ (paritySite (r - a)).2 ∧ (paritySite (r - a)).2 < 2 := by
      change 0 ≤ (r - a).2 % 2 ∧ (r - a).2 % 2 < 2
      omega
    rw [planeTopCorrelation_tsum_exchange _ _ hp₁ hp₂, neg_sub]
    have hpar :
        (((paritySite (r - a)).1 - (b - a).1) % 2,
          ((paritySite (r - a)).2 - (b - a).2) % 2) =
        paritySite (r - b) := by
      simp only [paritySite, Prod.fst_sub, Prod.snd_sub, Prod.mk.injEq]
      constructor <;> omega
    rw [hpar]

/-- Each parity-weighted two-cross product has its convergent
position sum on the canonical correlation coordinate. -/
private theorem planeTopTwoCross_hasSum_correlation (a b : Position) (c : Position → ℂ) :
    HasSum (fun t : Position => c (paritySite t) *
      (planeTopPhysicalLine (a - t) * planeTopPhysicalLine (b - t)))
      (∑ r : Fin 4, c (plaquetteOffset r) *
        ∑' x, planeTopCorrelationTerm (canonicalCorrelation (plaquetteOffset r) a b).1
          (canonicalCorrelation (plaquetteOffset r) a b).2 x) := by
  let F (r : Fin 4) (t : Position) := if paritySite t = plaquetteOffset r then
    c (plaquetteOffset r) * (planeTopPhysicalLine (a - t) * planeTopPhysicalLine (b - t))
    else 0
  have hs (r : Fin 4) : HasSum (F r)
      (c (plaquetteOffset r) *
        ∑' x, planeTopCorrelationTerm (canonicalCorrelation (plaquetteOffset r) a b).1
          (canonicalCorrelation (plaquetteOffset r) a b).2 x) := by
    let p := plaquetteOffset r
    rw [← canonicalCorrelation_tsum_eq]
    apply (Equiv.addRight a).hasSum_iff.mp
    refine ((planeTopCorrelationTerm_norm_summable (paritySite (p - a)) (b - a)).of_norm.hasSum
      |>.mul_left (c p)).congr_fun fun x => ?_
    change F r (x + a) = c p * planeTopCorrelationTerm (paritySite (p - a)) (b - a) x
    dsimp only [F, planeTopCorrelationTerm]
    change (if paritySite (x + a) = p then _ else 0) = c p *
      (if paritySite x = paritySite (p - a) then _ else 0)
    rw [if_congr (parity_translate_iff x a p (paritySite_plaquetteOffset r)) rfl rfl]
    by_cases h : paritySite x = paritySite (p - a)
    · rw [ite_eq_left h, ite_eq_left h]
      have ha : a - (x + a) = -x := by abel
      have hb : b - (x + a) = -(x - (b - a)) := by abel
      rw [ha, hb, planeTopPhysicalLine_neg, planeTopPhysicalLine_neg, neg_mul_neg]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  refine (hasSum_sum (fun r _ => hs r)).congr_fun fun t => ?_
  let f (r : Position) := c r *
    (planeTopPhysicalLine (a - t) * planeTopPhysicalLine (b - t))
  exact (sum_plaquette_residues t f).symm

private theorem correlation_zero_of_even (p d : Position) (h : p.1 = p.2) :
    (∑' x, planeTopCorrelationTerm p d x) = 0 := by
  have hz (x : Position) : planeTopCorrelationTerm p d x = 0 := by
    rw [planeTopCorrelationTerm]
    split_ifs with hp
    · have h' : x.1 % 2 = x.2 % 2 :=
        (congrArg Prod.fst hp).trans (h.trans (congrArg Prod.snd hp).symm)
      rw [topPhysicalLine_zero_of_same_parity _ h', zero_mul]
    · rfl
  simp only [hz, tsum_zero]

/-- An even checkerboard displacement in either pair makes that
parity contribution zero. -/
private theorem planeTopCanonicalCorrelation_zero_of_even (r a b : Position)
    (h : oddSite (a - r) = false ∨ oddSite (b - r) = false) :
    (∑' x, planeTopCorrelationTerm (canonicalCorrelation r a b).1
      (canonicalCorrelation r a b).2 x) = 0 := by
  have he (d : Position) (hd : oddSite (d - r) = false) :
      (paritySite (r - d)).1 = (paritySite (r - d)).2 := by
    simp only [oddSite, beq_eq_false_iff_ne, Prod.fst_sub, Prod.snd_sub] at hd
    simp only [paritySite, Prod.fst_sub, Prod.snd_sub]
    omega
  rw [← canonicalCorrelation_tsum_eq]
  rcases h with h | h
  · exact correlation_zero_of_even _ _ (he a h)
  · rw [planeTopCorrelation_tsum_exchange _ _ (by
        change 0 ≤ (r - a).1 % 2 ∧ (r - a).1 % 2 < 2
        omega) (by
        change 0 ≤ (r - a).2 % 2 ∧ (r - a).2 % 2 < 2
        omega)]
    apply correlation_zero_of_even
    dsimp only [paritySite, Prod.fst_sub, Prod.snd_sub]
    have hh := he b h
    change (r.1 - b.1) % 2 = (r.2 - b.2) % 2 at hh
    omega

end TiltedIsing.Impl.Reference.GMT17Native

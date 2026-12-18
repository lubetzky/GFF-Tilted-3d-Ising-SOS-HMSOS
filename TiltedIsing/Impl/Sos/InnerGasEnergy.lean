-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.InnerGas
public import TiltedIsing.Frozen.Defs.IsingEnergy
public import TiltedIsing.Impl.Tetris.QuotientPeriodicCounts

import TiltedIsing.Impl.Tetris.Witness

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open scoped Classical

private def innerOldEnergyBonds (n : ℕ+) (σ : Cube → Bool) : Set Bond :=
  {b | 0 ≤ b.1.1 ∧ b.1.1 < (n : ℤ) ∧
    0 ≤ b.1.2.1 ∧ b.1.2.1 < (n : ℤ) ∧
    σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}

/-- Disagreeing bonds in the representative cell adapted to the inner projected period
(§3.2 [`sec:sos`]): `x₁` ranges over `n`, `x₃` over `Θ₂`, and `x₂` is
unbounded. -/
def innerRebasedEnergyBonds (n Θ₂ : ℕ+) (σ : Cube → Bool) : Set Bond :=
  {b | 0 ≤ b.1.1 ∧ b.1.1 < (n : ℤ) ∧
    0 ≤ b.1.2.2 ∧ b.1.2.2 < (Θ₂ : ℤ) ∧
    σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}

private def innerRebaseEnergyTail (N T : ℤ) (c : Cube) : Cube :=
  (c.1, c.2.1 + (c.2.2 / T) * N, c.2.2 - (c.2.2 / T) * T)

private def innerEnergyPeriod (n Θ₂ : ℕ+) : Cube :=
  (0, (n : ℤ), -(Θ₂ : ℤ))

private def innerEnergyInvariantPeriods (σ : Cube → Bool) : AddSubgroup Cube where
  carrier := {v | ∀ c, σ (c + v) = σ c}
  zero_mem' := by intro c; simp
  add_mem' := by
    intro a b ha hb c
    change σ (c + (a + b)) = σ c
    rw [show c + (a + b) = (c + a) + b by abel, hb (c + a), ha c]
  neg_mem' := by
    intro a ha c
    have h := ha (c - a)
    simpa [sub_eq_add_neg] using h.symm

private theorem innerEnergy_periodMultiple (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (k : ℤ) (c : Cube) :
    σ (c + k • innerEnergyPeriod n Θ₂) = σ c := by
  let P := innerEnergyInvariantPeriods σ
  have hp : innerEnergyPeriod n Θ₂ ∈ P := by
    intro q
    change σ (q.1 + 0, q.2.1 + (n : ℤ), q.2.2 - (Θ₂ : ℤ)) = σ q
    simpa using (hσ.1 q).2
  have hk : k • innerEnergyPeriod n Θ₂ ∈ P := P.zsmul_mem hp k
  exact hk c

private theorem innerRebaseEnergyTail_eq_periodTranslate (n Θ₂ : ℕ+)
    (c : Cube) :
    innerRebaseEnergyTail (n : ℤ) (Θ₂ : ℤ) c =
      c + (c.2.2 / (Θ₂ : ℤ)) • innerEnergyPeriod n Θ₂ := by
  rcases c with ⟨x, y, z⟩
  simp [innerRebaseEnergyTail, innerEnergyPeriod, zsmul_eq_mul]
  <;> ring

private theorem innerEnergy_modShift (x k N : ℤ) (hN : N ≠ 0) :
    (x + k * N) % N = x % N := by
  simp [Int.add_emod, Int.mul_emod_right, hN]

private theorem innerEnergy_ediv_shift (x k N : ℤ) (hN : N ≠ 0)
    (hx₀ : 0 ≤ x) (hxN : x < N) :
    (x + k * N) / N = k := by
  have hmod : (x + k * N) % N = x := by
    rw [innerEnergy_modShift x k N hN, Int.emod_eq_of_lt hx₀ hxN]
  have hdiv := Int.emod_add_mul_ediv (x + k * N) N
  have hcalc : (x + k * N) % N + k * N = x + k * N := by rw [hmod]
  have hmul : ((x + k * N) / N) * N = k * N := by
    have := congrArg (fun z : ℤ => z - (x + k * N) % N) hdiv
    have h' := congrArg (fun z : ℤ => z - (x + k * N) % N) hcalc
    linarith
  exact mul_right_cancel₀ hN (by simpa [mul_comm] using hmul)

private theorem innerEnergy_remainder_of_ediv (x N : ℤ) (hN : 0 < N) :
    x - (x / N) * N = x % N := by
  have h : x % N + (x / N) * N = x := by
    simpa [mul_comm] using Int.emod_add_mul_ediv x N
  calc
    x - (x / N) * N = (x % N + (x / N) * N) - (x / N) * N := by rw [h]
    _ = x % N := by ring

private theorem innerEnergy_ediv_of_remainder (z k T : ℤ)
    (hT : T ≠ 0) (hz₀ : 0 ≤ z) (hzT : z < T) :
    (z + k * T) / T = k := by
  have hrem : (z + k * T) % T = z := by
    rw [innerEnergy_modShift z k T hT, Int.emod_eq_of_lt hz₀ hzT]
  have hdiv := Int.emod_add_mul_ediv (z + k * T) T
  have hcalc : (z + k * T) % T + k * T = z + k * T := by rw [hrem]
  have hmul : ((z + k * T) / T) * T = k * T := by
    have := congrArg (fun w : ℤ => w - (z + k * T) % T) hdiv
    have h' := congrArg (fun w : ℤ => w - (z + k * T) % T) hcalc
    linarith
  exact mul_right_cancel₀ hT (by simpa [mul_comm] using hmul)

/-- Canonical fundamental-cell representatives for the inner transverse quotient. The rectangle
`0 ≤ x₁ < n`, `0 ≤ x₃ < Θ₂` is a set of representatives even though the first period is
tilted by `Θ₁` (§3.2 [`sec:sos`]). -/
noncomputable def innerEnergyCanonicalSiteEquiv (n Θ₁ Θ₂ : ℕ+) :
    (Fin n × Fin Θ₂) ≃ TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂) := by
  classical
  let f : Fin n × Fin Θ₂ → TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂) :=
    fun p => QuotientAddGroup.mk
      (((p.1.val : ℕ) : ℤ), ((p.2.val : ℕ) : ℤ))
  letI : Finite (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)) :=
    transverseQuotientSites_finite _
  letI : Fintype (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)) := Fintype.ofFinite _
  have hf : Function.Injective f := by
    intro p q hpq
    have hmem :
        ((((p.1.val : ℕ) : ℤ), ((p.2.val : ℕ) : ℤ)) -
          (((q.1.val : ℕ) : ℤ), ((q.2.val : ℕ) : ℤ))) ∈
            innerTransverseLattice n Θ₁ Θ₂ := by
      change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ at hpq
      exact QuotientAddGroup.eq_iff_sub_mem.mp hpq
    change _ ∈ (innerPeriodMap n Θ₁ Θ₂).range at hmem
    rcases hmem with ⟨u, hu⟩
    have hfirst : (n : ℤ) * u.1 =
        ((p.1.val : ℕ) : ℤ) - ((q.1.val : ℕ) : ℤ) := by
      have h := congrArg Prod.fst hu
      simpa [innerPeriodMap_apply] using h
    have hsecond : -((Θ₁ : ℕ) : ℤ) * u.1 - (Θ₂ : ℤ) * u.2 =
        ((p.2.val : ℕ) : ℤ) - ((q.2.val : ℕ) : ℤ) := by
      have h := congrArg Prod.snd hu
      simpa [innerPeriodMap_apply] using h
    have hn : 0 < (n : ℤ) := by exact_mod_cast n.pos
    have ht : 0 < (Θ₂ : ℤ) := by exact_mod_cast Θ₂.pos
    have hp₁₀ : 0 ≤ ((p.1.val : ℕ) : ℤ) := Int.natCast_nonneg _
    have hq₁₀ : 0 ≤ ((q.1.val : ℕ) : ℤ) := Int.natCast_nonneg _
    have hp₁n : ((p.1.val : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast p.1.isLt
    have hq₁n : ((q.1.val : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast q.1.isLt
    have hu₁ : u.1 = 0 := by
      by_cases hpq' : ((q.1.val : ℕ) : ℤ) ≤ ((p.1.val : ℕ) : ℤ)
      · have hnonneg : 0 ≤
            ((p.1.val : ℕ) : ℤ) - ((q.1.val : ℕ) : ℤ) := by omega
        have hlt : ((p.1.val : ℕ) : ℤ) - ((q.1.val : ℕ) : ℤ) < (n : ℤ) := by omega
        have hmod := congrArg (fun z : ℤ => z % (n : ℤ)) hfirst
        rw [Int.mul_emod_right, Int.emod_eq_of_lt hnonneg hlt] at hmod
        have hzero : ((p.1.val : ℕ) : ℤ) - ((q.1.val : ℕ) : ℤ) = 0 := by
          simpa using hmod.symm
        have : (n : ℤ) * u.1 = 0 := by rw [hfirst, hzero]
        exact (mul_eq_zero.mp this).resolve_left (by omega)
      · have hnonneg : 0 ≤
            ((q.1.val : ℕ) : ℤ) - ((p.1.val : ℕ) : ℤ) := by omega
        have hlt : ((q.1.val : ℕ) : ℤ) - ((p.1.val : ℕ) : ℤ) < (n : ℤ) := by omega
        have hneg : (n : ℤ) * (-u.1) =
            ((q.1.val : ℕ) : ℤ) - ((p.1.val : ℕ) : ℤ) := by linarith
        have hmod := congrArg (fun z : ℤ => z % (n : ℤ)) hneg
        rw [Int.mul_emod_right, Int.emod_eq_of_lt hnonneg hlt] at hmod
        have hzero : ((q.1.val : ℕ) : ℤ) - ((p.1.val : ℕ) : ℤ) = 0 := by
          simpa using hmod.symm
        have : (n : ℤ) * (-u.1) = 0 := by rw [hneg, hzero]
        have hzeroU : -u.1 = 0 := (mul_eq_zero.mp this).resolve_left (by omega)
        omega
    have hp₁eq : p.1.val = q.1.val := by
      exact_mod_cast (show ((p.1.val : ℕ) : ℤ) = ((q.1.val : ℕ) : ℤ) by
        have := hfirst
        rw [hu₁] at this
        omega)
    have hp₂₀ : 0 ≤ ((p.2.val : ℕ) : ℤ) := Int.natCast_nonneg _
    have hq₂₀ : 0 ≤ ((q.2.val : ℕ) : ℤ) := Int.natCast_nonneg _
    have hp₂t : ((p.2.val : ℕ) : ℤ) < (Θ₂ : ℤ) := by exact_mod_cast p.2.isLt
    have hq₂t : ((q.2.val : ℕ) : ℤ) < (Θ₂ : ℤ) := by exact_mod_cast q.2.isLt
    have hu₂ : u.2 = 0 := by
      rw [hu₁] at hsecond
      have hsecond' : (Θ₂ : ℤ) * (-u.2) =
          ((p.2.val : ℕ) : ℤ) - ((q.2.val : ℕ) : ℤ) := by
        simpa using hsecond
      by_cases hpq' : ((q.2.val : ℕ) : ℤ) ≤ ((p.2.val : ℕ) : ℤ)
      · have hnonneg : 0 ≤
            ((p.2.val : ℕ) : ℤ) - ((q.2.val : ℕ) : ℤ) := by omega
        have hlt : ((p.2.val : ℕ) : ℤ) - ((q.2.val : ℕ) : ℤ) < (Θ₂ : ℤ) := by omega
        have hmod := congrArg (fun z : ℤ => z % (Θ₂ : ℤ)) hsecond'
        rw [Int.mul_emod_right, Int.emod_eq_of_lt hnonneg hlt] at hmod
        have hzero : ((p.2.val : ℕ) : ℤ) - ((q.2.val : ℕ) : ℤ) = 0 := by
          simpa using hmod.symm
        have hzeroU : (Θ₂ : ℤ) * (-u.2) = 0 := by rw [hsecond', hzero]
        have : -u.2 = 0 := (mul_eq_zero.mp hzeroU).resolve_left (by omega)
        omega
      · have hnonneg : 0 ≤
            ((q.2.val : ℕ) : ℤ) - ((p.2.val : ℕ) : ℤ) := by omega
        have hlt : ((q.2.val : ℕ) : ℤ) - ((p.2.val : ℕ) : ℤ) < (Θ₂ : ℤ) := by omega
        have hpos : (Θ₂ : ℤ) * u.2 =
            ((q.2.val : ℕ) : ℤ) - ((p.2.val : ℕ) : ℤ) := by linarith [hsecond']
        have hmod := congrArg (fun z : ℤ => z % (Θ₂ : ℤ)) hpos
        rw [Int.mul_emod_right, Int.emod_eq_of_lt hnonneg hlt] at hmod
        have hzero : ((q.2.val : ℕ) : ℤ) - ((p.2.val : ℕ) : ℤ) = 0 := by
          simpa using hmod.symm
        have hzeroU : (Θ₂ : ℤ) * u.2 = 0 := by rw [hpos, hzero]
        exact (mul_eq_zero.mp hzeroU).resolve_left (by omega)
    have hp₂eq : p.2.val = q.2.val := by
      exact_mod_cast (show ((p.2.val : ℕ) : ℤ) = ((q.2.val : ℕ) : ℤ) by
        rw [hu₁, hu₂] at hsecond
        omega)
    apply Prod.ext
    · exact Fin.ext hp₁eq
    · exact Fin.ext hp₂eq
  have hcard : Fintype.card (Fin n × Fin Θ₂) =
      Fintype.card (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [← Nat.card_eq_fintype_card]
    simpa [innerQuotientCarrier, TransverseQuotientSites, InnerSquareTorus] using
      (innerSquareTorus_card n Θ₁ Θ₂).symm
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩)

/-- The chosen representative of a canonical inner quotient site. -/
def innerEnergyCanonicalSquare {n Θ₂ : ℕ+} (p : Fin n × Fin Θ₂) : Square :=
  (((p.1.val : ℕ) : ℤ), ((p.2.val : ℕ) : ℤ))

/-- Dot multiplicities do not depend on which lift of an inner quotient site is used. -/
private theorem innerEnergy_dot_eq_of_same_quotient_site
    (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool)
    (hσ : IsQuotientPeriodicConfig (innerQuotientCarrier n Θ₁ Θ₂) σ)
    (p : Fin n × Fin Θ₂) :
    dots σ (innerEnergyCanonicalSquare p) =
      dots σ (quotientSiteRepresentative (innerQuotientCarrier n Θ₁ Θ₂)
        (innerEnergyCanonicalSiteEquiv n Θ₁ Θ₂ p)) := by
  let Q := innerQuotientCarrier n Θ₁ Θ₂
  let x := innerEnergyCanonicalSquare p
  let v := innerEnergyCanonicalSiteEquiv n Θ₁ Θ₂ p
  have hq : QuotientAddGroup.mk (s := Q.periods) x =
      QuotientAddGroup.mk (s := Q.periods) (quotientSiteRepresentative Q v) := by
    calc
      QuotientAddGroup.mk (s := Q.periods) x = v := by
        change QuotientAddGroup.mk (s := Q.periods) x =
          innerEnergyCanonicalSiteEquiv n Θ₁ Θ₂ p
        rfl
      _ = QuotientAddGroup.mk (quotientSiteRepresentative Q v) :=
        (quotientSiteRepresentative_spec Q v).symm
  have hmem : x - quotientSiteRepresentative Q v ∈ Q.periods :=
    QuotientAddGroup.eq_iff_sub_mem.mp hq
  let u : Q.periods := ⟨x - quotientSiteRepresentative Q v, hmem⟩
  have htranslate : x = quotientSiteRepresentative Q v + (u : Square) := by
    dsimp [u]
    abel
  change dots σ x = dots σ (quotientSiteRepresentative Q v)
  rw [htranslate]
  exact quotientConfig_dots_period Q σ hσ u (quotientSiteRepresentative Q v)

/-- Opposite arrow minima do not depend on the lift chosen for an inner quotient edge orbit. -/
private theorem innerEnergy_arrMin_eq_of_same_quotient_edge
    (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool)
    (hσ : IsQuotientPeriodicConfig (innerQuotientCarrier n Θ₁ Θ₂) σ)
    (p : Fin n × Fin Θ₂) (j : Fin 2) :
    arrMin σ
        (innerEnergyCanonicalSquare p,
          innerEnergyCanonicalSquare p + quotientDirectionVector j) =
      arrMin σ (quotientEdgeLift (innerQuotientCarrier n Θ₁ Θ₂)
        (innerEnergyCanonicalSiteEquiv n Θ₁ Θ₂ p, j)) := by
  let Q := innerQuotientCarrier n Θ₁ Θ₂
  let x := innerEnergyCanonicalSquare p
  let v := innerEnergyCanonicalSiteEquiv n Θ₁ Θ₂ p
  let r := quotientSiteRepresentative Q v
  have hq : QuotientAddGroup.mk (s := Q.periods) x = QuotientAddGroup.mk (s := Q.periods) r := by
    calc
      QuotientAddGroup.mk (s := Q.periods) x = v := by
        change QuotientAddGroup.mk (s := Q.periods) x =
          innerEnergyCanonicalSiteEquiv n Θ₁ Θ₂ p
        rfl
      _ = QuotientAddGroup.mk (s := Q.periods) r :=
        (quotientSiteRepresentative_spec Q v).symm
  have hmem : x - r ∈ Q.periods := QuotientAddGroup.eq_iff_sub_mem.mp hq
  let u : Q.periods := ⟨x - r, hmem⟩
  have htranslate : x = r + (u : Square) := by
    dsimp [u]
    abel
  have hhead : x + quotientDirectionVector j =
      (r + quotientDirectionVector j) + (u : Square) := by
    rw [htranslate]
    abel
  change arrMin σ (x, x + quotientDirectionVector j) =
    arrMin σ (quotientEdgeLift Q (v, j))
  rw [hhead, htranslate]
  simp only [quotientEdgeLift]
  simp only [arrMin]
  rw [quotientConfig_arrows_period Q σ hσ u r (r + quotientDirectionVector j),
    quotientConfig_arrows_period Q σ hσ u (r + quotientDirectionVector j) r]

/-- Reindex the quotient excess through the canonical rectangle of the inner torus. This is the
finite-cell bookkeeping needed to compare the quotient defect energy with the original tilted
period cell (Lemma 3.15 [`lem:sos-inner-gas`]). -/
theorem innerGas_quotientPreimageExcessOn_eq_canonicalCell
    (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool)
    (hσ : IsQuotientPeriodicConfig (innerQuotientCarrier n Θ₁ Θ₂) σ)
    (D : Set (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂))) :
    quotientPreimageExcessOn (innerQuotientCarrier n Θ₁ Θ₂) σ D =
      (∑ p : Fin n × Fin Θ₂,
        if innerEnergyCanonicalSiteEquiv n Θ₁ Θ₂ p ∈ D then
          dots σ (innerEnergyCanonicalSquare p) - 1 else 0) +
      2 * (∑ p : Fin n × Fin Θ₂, ∑ j : Fin 2,
      if quotientEdgeTouchesSupport D
            (innerEnergyCanonicalSiteEquiv n Θ₁ Θ₂ p, j) then
          arrMin σ (innerEnergyCanonicalSquare p,
            innerEnergyCanonicalSquare p + quotientDirectionVector j) else 0) := by
  classical
  let Q := innerQuotientCarrier n Θ₁ Θ₂
  let e := innerEnergyCanonicalSiteEquiv n Θ₁ Θ₂
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  have hsites :
      (∑ p : Fin n × Fin Θ₂,
        if e p ∈ D then dots σ (innerEnergyCanonicalSquare p) - 1 else 0) =
      ∑ v : TransverseQuotientSites Q,
        if v ∈ D then dots σ (quotientSiteRepresentative Q v) - 1 else 0 :=
    Fintype.sum_equiv e
    (fun p : Fin n × Fin Θ₂ =>
      if e p ∈ D then dots σ (innerEnergyCanonicalSquare p) - 1 else 0)
    (fun v : TransverseQuotientSites Q =>
      if v ∈ D then dots σ (quotientSiteRepresentative Q v) - 1 else 0)
    (by
      intro p
      by_cases hp : e p ∈ D
      · simp [hp]
        exact congrArg (fun z : ℕ => z - 1)
          (innerEnergy_dot_eq_of_same_quotient_site n Θ₁ Θ₂ σ hσ p)
      · simp [hp])
  have hedges :
      (∑ pj : (Fin n × Fin Θ₂) × Fin 2,
        if quotientEdgeTouchesSupport D (e pj.1, pj.2) then
          arrMin σ (innerEnergyCanonicalSquare pj.1,
            innerEnergyCanonicalSquare pj.1 + quotientDirectionVector pj.2) else 0) =
      ∑ v : TransverseQuotientSites Q × Fin 2,
        if quotientEdgeTouchesSupport D v then
          arrMin σ (quotientEdgeLift Q v) else 0 :=
    Fintype.sum_equiv (e.prodCongr (Equiv.refl (Fin 2)))
    (fun pj : (Fin n × Fin Θ₂) × Fin 2 =>
      if quotientEdgeTouchesSupport D (e pj.1, pj.2) then
        arrMin σ (innerEnergyCanonicalSquare pj.1,
          innerEnergyCanonicalSquare pj.1 + quotientDirectionVector pj.2) else 0)
    (fun v : TransverseQuotientSites Q × Fin 2 =>
      if quotientEdgeTouchesSupport D v then
        arrMin σ (quotientEdgeLift Q v) else 0)
    (by
      intro pj
      have hmin := innerEnergy_arrMin_eq_of_same_quotient_edge
        n Θ₁ Θ₂ σ hσ pj.1 pj.2
      change (if quotientEdgeTouchesSupport D (e pj.1, pj.2) then
          arrMin σ (innerEnergyCanonicalSquare pj.1,
            innerEnergyCanonicalSquare pj.1 + quotientDirectionVector pj.2) else 0) =
        (if quotientEdgeTouchesSupport D (e pj.1, pj.2) then
          arrMin σ (quotientEdgeLift Q (e pj.1, pj.2)) else 0)
      by_cases ht : quotientEdgeTouchesSupport D (e pj.1, pj.2)
      · simp [ht, hmin, Q] <;> rfl
      · simp [ht])
  change
    ((∑ v : TransverseQuotientSites Q,
        if v ∈ D then dots σ (quotientSiteRepresentative Q v) - 1 else 0) +
      2 * (∑ v : QuotientEdgeOrbit Q,
        if quotientEdgeTouchesSupport D v then
          arrMin σ (quotientEdgeLift Q v) else 0)) = _
  rw [← hsites, ← hedges]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Reindex the frozen Ising energy cell by projected inner periods: the `x₂` representative
range becomes unbounded and `x₃` ranges over one `Θ₂` interval. This is the cell change used to
identify the inner quotient's dot-and-arrow energy with the frozen `isingEnergy`
(Lemma 3.15 [`lem:sos-inner-gas`]). -/
theorem isingEnergy_eq_innerRebasedEnergyBonds_ncard
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.isingEnergy n σ = (innerRebasedEnergyBonds n Θ₂ σ).ncard := by
  classical
  have hN : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hT : (Θ₂ : ℤ) ≠ 0 := by exact_mod_cast Θ₂.ne_zero
  have hTpos : 0 < (Θ₂ : ℤ) := by exact_mod_cast Θ₂.pos
  change (innerOldEnergyBonds n σ).ncard =
    (innerRebasedEnergyBonds n Θ₂ σ).ncard
  apply Set.ncard_congr (fun b _ => (innerRebaseEnergyTail (n : ℤ) (Θ₂ : ℤ) b.1, b.2))
  · intro b hb
    rcases b with ⟨⟨x, y, z⟩, i⟩
    rcases hb with ⟨hx₀, hxN, hy₀, hyN, hdis⟩
    have hzmod := innerEnergy_remainder_of_ediv z (Θ₂ : ℤ) hTpos
    have htail := innerRebaseEnergyTail_eq_periodTranslate n Θ₂ (x, y, z)
    have htailSpin := innerEnergy_periodMultiple n Θ₁ Θ₂ M σ hσ
      (z / (Θ₂ : ℤ)) (x, y, z)
    have htailEq := innerRebaseEnergyTail_eq_periodTranslate n Θ₂ (x, y, z)
    have hheadSpin := innerEnergy_periodMultiple n Θ₁ Θ₂ M σ hσ
      (z / (Θ₂ : ℤ)) ((x, y, z) + TiltedIsing.unitVec i)
    have hheadEq : innerRebaseEnergyTail (n : ℤ) (Θ₂ : ℤ) (x, y, z) +
        TiltedIsing.unitVec i =
          ((x, y, z) + TiltedIsing.unitVec i) +
            (z / (Θ₂ : ℤ)) • innerEnergyPeriod n Θ₂ := by
      rw [htailEq]
      abel
    have hspinTail : σ (innerRebaseEnergyTail (n : ℤ) (Θ₂ : ℤ) (x, y, z)) =
        σ (x, y, z) := by rw [htailEq]; exact htailSpin
    have hspinHead : σ (innerRebaseEnergyTail (n : ℤ) (Θ₂ : ℤ) (x, y, z) +
        TiltedIsing.unitVec i) = σ ((x, y, z) + TiltedIsing.unitVec i) := by
      rw [hheadEq]
      exact hheadSpin
    refine ⟨hx₀, hxN, ?_, ?_, ?_⟩
    · rw [innerRebaseEnergyTail]
      rw [hzmod]
      exact Int.emod_nonneg _ hT
    · rw [innerRebaseEnergyTail]
      rw [hzmod]
      exact Int.emod_lt_of_pos _ hTpos
    · intro heq
      apply hdis
      calc
        σ (x, y, z) = σ (innerRebaseEnergyTail (n : ℤ) (Θ₂ : ℤ) (x, y, z)) :=
          hspinTail.symm
        _ = σ (innerRebaseEnergyTail (n : ℤ) (Θ₂ : ℤ) (x, y, z) +
          TiltedIsing.unitVec i) := heq
        _ = σ ((x, y, z) + TiltedIsing.unitVec i) := hspinHead
  · intro a b ha hb hab
    rcases a with ⟨⟨x, y, z⟩, i⟩
    rcases b with ⟨⟨x', y', z'⟩, j⟩
    have hxy : x = x' := by
      have := congrArg (fun q : Bond => q.1.1) hab
      simpa [innerRebaseEnergyTail] using this
    have hij : i = j := congrArg Prod.snd hab
    have hyy : y + (z / (Θ₂ : ℤ)) * (n : ℤ) =
        y' + (z' / (Θ₂ : ℤ)) * (n : ℤ) := by
      have := congrArg (fun q : Bond => q.1.2.1) hab
      simpa [innerRebaseEnergyTail] using this
    have hzz : z - (z / (Θ₂ : ℤ)) * (Θ₂ : ℤ) =
        z' - (z' / (Θ₂ : ℤ)) * (Θ₂ : ℤ) := by
      have := congrArg (fun q : Bond => q.1.2.2) hab
      simpa [innerRebaseEnergyTail] using this
    have hy₀ : 0 ≤ y := ha.2.2.1
    have hyN : y < (n : ℤ) := ha.2.2.2.1
    have hy'₀ : 0 ≤ y' := hb.2.2.1
    have hy'N : y' < (n : ℤ) := hb.2.2.2.1
    have hres : y = y' := by
      have hresy := congrArg (fun q : ℤ => q % (n : ℤ)) hyy
      rw [innerEnergy_modShift y (z / (Θ₂ : ℤ)) (n : ℤ) hN,
        Int.emod_eq_of_lt hy₀ hyN] at hresy
      rw [innerEnergy_modShift y' (z' / (Θ₂ : ℤ)) (n : ℤ) hN,
        Int.emod_eq_of_lt hy'₀ hy'N] at hresy
      exact hresy
    have hquot : z / (Θ₂ : ℤ) = z' / (Θ₂ : ℤ) := by
      have hmul : (z / (Θ₂ : ℤ)) * (n : ℤ) =
          (z' / (Θ₂ : ℤ)) * (n : ℤ) := by
        rw [hres] at hyy
        exact add_left_cancel hyy
      exact mul_right_cancel₀ hN (by simpa [mul_comm] using hmul)
    have hz : z = z' := by
      rw [hquot] at hzz
      exact sub_left_inj.mp hzz
    apply Prod.ext
    · apply Prod.ext
      · exact hxy
      · exact Prod.ext hres hz
    · exact hij
  · intro b hb
    rcases b with ⟨⟨x, y, z⟩, i⟩
    rcases hb with ⟨hx₀, hxN, hz₀, hzT, hdis⟩
    let k : ℤ := y / (n : ℤ)
    let y₀ : ℤ := y % (n : ℤ)
    let z₀ : ℤ := z + k * (Θ₂ : ℤ)
    let a : Bond := ((x, y₀, z₀), i)
    have hy₀ : 0 ≤ y₀ := by dsimp [y₀]; exact Int.emod_nonneg _ hN
    have hyN : y₀ < (n : ℤ) := by dsimp [y₀]; exact Int.emod_lt_of_pos _ (by exact_mod_cast n.pos)
    have hyremainder : y₀ + k * (n : ℤ) = y := by
      dsimp [y₀, k]
      rw [mul_comm]
      exact Int.emod_add_mul_ediv y (n : ℤ)
    have hzquot : z₀ / (Θ₂ : ℤ) = k := by
      dsimp [z₀]
      exact innerEnergy_ediv_of_remainder z k (Θ₂ : ℤ) hT hz₀ hzT
    have hzeq : z₀ - (z₀ / (Θ₂ : ℤ)) * (Θ₂ : ℤ) = z := by
      dsimp [z₀]
      rw [hzquot]
      ring
    have hzeq' : z₀ - k * (Θ₂ : ℤ) = z := by simpa [hzquot] using hzeq
    have htail : innerRebaseEnergyTail (n : ℤ) (Θ₂ : ℤ) (x, y₀, z₀) =
        (x, y, z) := by
      simp [innerRebaseEnergyTail, hzquot, hyremainder, hzeq']
    have htailSpin := innerEnergy_periodMultiple n Θ₁ Θ₂ M σ hσ
      (z₀ / (Θ₂ : ℤ)) (x, y₀, z₀)
    have hheadSpin := innerEnergy_periodMultiple n Θ₁ Θ₂ M σ hσ
      (z₀ / (Θ₂ : ℤ)) ((x, y₀, z₀) + TiltedIsing.unitVec i)
    have ha : a ∈ innerOldEnergyBonds n σ := by
      refine ⟨hx₀, hxN, hy₀, hyN, ?_⟩
      have hspinTail : σ (x, y, z) = σ (x, y₀, z₀) := by
        rw [← htail]
        rw [innerRebaseEnergyTail_eq_periodTranslate n Θ₂ (x, y₀, z₀)]
        exact htailSpin
      have hheadEq : (x, y, z) + TiltedIsing.unitVec i =
          ((x, y₀, z₀) + TiltedIsing.unitVec i) +
            (z₀ / (Θ₂ : ℤ)) • innerEnergyPeriod n Θ₂ := by
        rw [← htail]
        rw [innerRebaseEnergyTail_eq_periodTranslate n Θ₂ (x, y₀, z₀)]
        abel
      have hspinHead : σ ((x, y, z) + TiltedIsing.unitVec i) =
          σ ((x, y₀, z₀) + TiltedIsing.unitVec i) := by
        rw [hheadEq]
        exact hheadSpin
      intro hnot
      have hnot' : σ (x, y₀, z₀) =
          σ ((x, y₀, z₀) + TiltedIsing.unitVec i) := by
        simpa [a] using hnot
      apply hdis
      calc
        σ (x, y, z) = σ (x, y₀, z₀) := hspinTail
        _ = σ ((x, y₀, z₀) + TiltedIsing.unitVec i) := hnot'
        _ = σ ((x, y, z) + TiltedIsing.unitVec i) := hspinHead.symm
    refine ⟨a, ha, ?_⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · change y₀ + (z₀ / (Θ₂ : ℤ)) * (n : ℤ) = y
          simpa [hzquot] using hyremainder
        · change z₀ - (z₀ / (Θ₂ : ℤ)) * (Θ₂ : ℤ) = z
          exact hzeq
    · rfl

/-! The next declarations split the rebased bond cell into its quotient-site dot and edge-arrow
occurrences. -/

/-- The three-dimensional bond tail over a canonical inner quotient site and a level in the
unbounded sorting coordinate. -/
private def innerEnergyCellCube {n Θ₂ : ℕ+} (p : Fin n × Fin Θ₂) (z : ℤ) : Cube :=
  ((innerEnergyCanonicalSquare p).1, z, (innerEnergyCanonicalSquare p).2)

/-- Disagreement levels in one direction of one canonical inner quotient cell. -/
private def innerEnergyCellPositions {n Θ₂ : ℕ+} (σ : Cube → Bool)
    (p : Fin n × Fin Θ₂) (i : Fin 3) : Set ℤ :=
  {z | σ (innerEnergyCellCube p z) ≠
    σ (innerEnergyCellCube p z + TiltedIsing.unitVec i)}

/-- Bonds contributed by a fixed quotient site and direction. -/
private def innerEnergyCellBonds {n Θ₂ : ℕ+} (σ : Cube → Bool)
    (p : Fin n × Fin Θ₂) (i : Fin 3) : Set Bond :=
  (innerEnergyCellPositions σ p i).image (fun z => (innerEnergyCellCube p z, i))

/-- Positive transverse edge from a canonical inner quotient site. -/
def innerEnergyPositiveEdge {n Θ₂ : ℕ+} (p : Fin n × Fin Θ₂) (j : Fin 2) : Square × Square :=
  let x := innerEnergyCanonicalSquare p
  if j.val = 0 then (x, (x.1 + 1, x.2)) else (x, (x.1, x.2 + 1))

/-- Dot and arrow energy over the canonical cell of the inner quotient. -/
noncomputable def innerGasOrbitEnergy (n Θ₂ : ℕ+) (σ : Cube → Bool) : ℕ :=
  (∑ p : Fin n × Fin Θ₂, dots σ (innerEnergyCanonicalSquare p)) +
    ∑ p : Fin n × Fin Θ₂, ∑ j : Fin 2,
      (arrows σ (innerEnergyPositiveEdge p j).1 (innerEnergyPositiveEdge p j).2 +
        arrows σ (innerEnergyPositiveEdge p j).2 (innerEnergyPositiveEdge p j).1)

private theorem innerEnergyCellPositions_zero {n Θ₂ : ℕ+} (σ : Cube → Bool)
    (p : Fin n × Fin Θ₂) :
    innerEnergyCellPositions σ p 0 =
      arrowLevels (innerGasCoordinateSwap σ) (innerEnergyCanonicalSquare p)
          (innerEnergyPositiveEdge p 0).2 ∪
        arrowLevels (innerGasCoordinateSwap σ) (innerEnergyPositiveEdge p 0).2
          (innerEnergyCanonicalSquare p) := by
  let x := innerEnergyCanonicalSquare p
  ext z
  cases h0 : σ (x.1, z, x.2) <;> cases h1 : σ (x.1 + 1, z, x.2) <;>
    all_goals
      have hh0 := h0
      have hh1 := h1
      simp [x, innerEnergyCanonicalSquare] at hh0 hh1
      simp [innerEnergyCellPositions, innerEnergyCellCube, innerEnergyPositiveEdge,
        arrowLevels, column, fiber, setCubeCoord, innerGasCoordinateSwap_apply,
        innerEnergyCanonicalSquare, TiltedIsing.unitVec, Prod.add_def, hh0, hh1]

private theorem innerEnergyCellPositions_one {n Θ₂ : ℕ+} (σ : Cube → Bool)
    (p : Fin n × Fin Θ₂) :
    innerEnergyCellPositions σ p 1 =
      dotLevels (innerGasCoordinateSwap σ) (innerEnergyCanonicalSquare p) := by
  let x := innerEnergyCanonicalSquare p
  ext z
  simp [innerEnergyCellPositions, innerEnergyCellCube, dotLevels, column, fiber,
    setCubeCoord, innerGasCoordinateSwap, innerGasCubeSwap, x,
    TiltedIsing.unitVec, Prod.add_def]

private theorem innerEnergyCellPositions_two {n Θ₂ : ℕ+} (σ : Cube → Bool)
    (p : Fin n × Fin Θ₂) :
    innerEnergyCellPositions σ p 2 =
      arrowLevels (innerGasCoordinateSwap σ) (innerEnergyCanonicalSquare p)
          (innerEnergyPositiveEdge p 1).2 ∪
        arrowLevels (innerGasCoordinateSwap σ) (innerEnergyPositiveEdge p 1).2
          (innerEnergyCanonicalSquare p) := by
  let x := innerEnergyCanonicalSquare p
  ext z
  cases h0 : σ (x.1, z, x.2) <;> cases h1 : σ (x.1, z, x.2 + 1) <;>
    all_goals
      have hh0 := h0
      have hh1 := h1
      simp [x, innerEnergyCanonicalSquare] at hh0 hh1
      simp [innerEnergyCellPositions, innerEnergyCellCube, innerEnergyPositiveEdge,
        arrowLevels, column, fiber, setCubeCoord, innerGasCoordinateSwap_apply,
        innerEnergyCanonicalSquare, TiltedIsing.unitVec, Prod.add_def, hh0, hh1]

private theorem innerEnergyCellPositions_finite {n Θ₂ : ℕ+} {σ : Cube → Bool}
    (hends : HasVerticalEnds (innerGasCoordinateSwap σ))
    (p : Fin n × Fin Θ₂) (i : Fin 3) :
    (innerEnergyCellPositions σ p i).Finite := by
  let τ := innerGasCoordinateSwap σ
  let x := innerEnergyCanonicalSquare p
  fin_cases i
  · change (innerEnergyCellPositions σ p 0).Finite
    rw [innerEnergyCellPositions_zero]
    exact (arrowLevels_finite (hends x) (hends (innerEnergyPositiveEdge p 0).2)).union
      (arrowLevels_finite (hends (innerEnergyPositiveEdge p 0).2) (hends x))
  · change (innerEnergyCellPositions σ p 1).Finite
    rw [innerEnergyCellPositions_one]
    exact dotLevels_finite (hends x)
  · change (innerEnergyCellPositions σ p 2).Finite
    rw [innerEnergyCellPositions_two]
    exact (arrowLevels_finite (hends x) (hends (innerEnergyPositiveEdge p 1).2)).union
      (arrowLevels_finite (hends (innerEnergyPositiveEdge p 1).2) (hends x))

private theorem innerEnergyCellBonds_finite {n Θ₂ : ℕ+} {σ : Cube → Bool}
    (hends : HasVerticalEnds (innerGasCoordinateSwap σ))
    (p : Fin n × Fin Θ₂) (i : Fin 3) :
    (innerEnergyCellBonds σ p i).Finite :=
  (innerEnergyCellPositions_finite hends p i).image
    (fun z => (innerEnergyCellCube p z, i))

private theorem innerEnergyCellBonds_ncard {n Θ₂ : ℕ+} {σ : Cube → Bool}
    (hends : HasVerticalEnds (innerGasCoordinateSwap σ))
    (p : Fin n × Fin Θ₂) (i : Fin 3) :
    (innerEnergyCellBonds σ p i).ncard =
      if i.val = 1 then dots (innerGasCoordinateSwap σ) (innerEnergyCanonicalSquare p)
      else
        arrows (innerGasCoordinateSwap σ) (innerEnergyCanonicalSquare p)
          (innerEnergyPositiveEdge p (if i.val = 0 then 0 else 1)).2 +
        arrows (innerGasCoordinateSwap σ)
          (innerEnergyPositiveEdge p (if i.val = 0 then 0 else 1)).2
          (innerEnergyCanonicalSquare p) := by
  classical
  let τ := innerGasCoordinateSwap σ
  let x := innerEnergyCanonicalSquare p
  have hinj (axis : Fin 3) :
      Function.Injective (fun z : ℤ => (innerEnergyCellCube p z, axis)) := by
    intro z z' heq
    exact congrArg (fun b : Bond => b.1.2.1) heq
  fin_cases i
  · have hset := innerEnergyCellPositions_zero σ p
    have hdisj : Disjoint (arrowLevels τ x (innerEnergyPositiveEdge p 0).2)
        (arrowLevels τ (innerEnergyPositiveEdge p 0).2 x) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      simp only [arrowLevels, Set.mem_setOf_eq] at hz hz'
      rcases hz with ⟨_, hright⟩
      rcases hz' with ⟨hleft, _⟩
      simp_all
    change (innerEnergyCellBonds σ p 0).ncard = _
    rw [innerEnergyCellBonds, Set.ncard_image_of_injective _ (hinj 0), hset,
      Set.ncard_union_eq hdisj (arrowLevels_finite (hends x)
        (hends (innerEnergyPositiveEdge p 0).2))
        (arrowLevels_finite (hends (innerEnergyPositiveEdge p 0).2) (hends x))]
    simp [arrows, τ, x, innerEnergyPositiveEdge, innerEnergyCanonicalSquare]
  · change (innerEnergyCellBonds σ p 1).ncard = dots τ x
    rw [innerEnergyCellBonds, Set.ncard_image_of_injective _ (hinj 1),
      innerEnergyCellPositions_one]
    rfl
  · have hset := innerEnergyCellPositions_two σ p
    have hdisj : Disjoint (arrowLevels τ x (innerEnergyPositiveEdge p 1).2)
        (arrowLevels τ (innerEnergyPositiveEdge p 1).2 x) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      simp only [arrowLevels, Set.mem_setOf_eq] at hz hz'
      rcases hz with ⟨_, hright⟩
      rcases hz' with ⟨hleft, _⟩
      simp_all
    change (innerEnergyCellBonds σ p 2).ncard = _
    rw [innerEnergyCellBonds, Set.ncard_image_of_injective _ (hinj 2), hset,
      Set.ncard_union_eq hdisj (arrowLevels_finite (hends x)
        (hends (innerEnergyPositiveEdge p 1).2))
        (arrowLevels_finite (hends (innerEnergyPositiveEdge p 1).2) (hends x))]
    simp [arrows, τ, x, innerEnergyPositiveEdge, innerEnergyCanonicalSquare]

private abbrev InnerEnergyIndex (n Θ₂ : ℕ+) := (Fin n × Fin Θ₂) × Fin 3

private def innerEnergyBondSet {n Θ₂ : ℕ+} (σ : Cube → Bool)
    (q : InnerEnergyIndex n Θ₂) : Set Bond := innerEnergyCellBonds σ q.1 q.2

private theorem innerRebasedEnergyBonds_eq_iUnion {n Θ₂ : ℕ+} (σ : Cube → Bool) :
    innerRebasedEnergyBonds n Θ₂ σ = ⋃ q : InnerEnergyIndex n Θ₂, innerEnergyBondSet σ q := by
  classical
  ext b
  constructor
  · intro hb
    rcases b with ⟨⟨x, y, z⟩, axis⟩
    rcases hb with ⟨hx₀, hxN, hz₀, hzT, hdis⟩
    have hn : (n : ℕ) ≠ 0 := Nat.ne_of_gt n.pos
    have hTn : (Θ₂ : ℕ) ≠ 0 := Nat.ne_of_gt Θ₂.pos
    let a : Fin n := ⟨x.toNat, by
      have hlt := (Int.toNat_lt_of_ne_zero hn).2 hxN
      simpa using hlt⟩
    let c : Fin Θ₂ := ⟨z.toNat, by
      have hlt := (Int.toNat_lt_of_ne_zero hTn).2 hzT
      simpa using hlt⟩
    have hxa : (a.val : ℤ) = x := by simp [a, Int.toNat_of_nonneg hx₀]
    have hzc : (c.val : ℤ) = z := by simp [c, Int.toNat_of_nonneg hz₀]
    refine Set.mem_iUnion.mpr ⟨((a, c), axis), ?_⟩
    rw [innerEnergyBondSet, innerEnergyCellBonds, Set.mem_image]
    refine ⟨y, ?_, ?_⟩
    · change σ (innerEnergyCellCube (a, c) y) ≠
        σ (innerEnergyCellCube (a, c) y + TiltedIsing.unitVec axis)
      have hcoord : innerEnergyCellCube (a, c) y = (x, y, z) := by
        simp [innerEnergyCellCube, innerEnergyCanonicalSquare, hxa, hzc]
      rw [hcoord]
      exact hdis
    · apply Prod.ext
      · apply Prod.ext
        · simp [innerEnergyCellCube, innerEnergyCanonicalSquare, hxa]
        · apply Prod.ext <;> simp [innerEnergyCellCube, innerEnergyCanonicalSquare, hzc]
      · rfl
  · intro hb
    rcases Set.mem_iUnion.mp hb with ⟨q, hb⟩
    rcases q with ⟨p, axis⟩
    rcases p with ⟨a, c⟩
    simp only [innerEnergyBondSet, innerEnergyCellBonds, Set.mem_image] at hb
    rcases hb with ⟨y, hy, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 0 ≤ (a.val : ℤ)
      exact_mod_cast Nat.zero_le a.val
    · change ((a.val : ℕ) : ℤ) < (n : ℤ)
      exact_mod_cast a.isLt
    · change 0 ≤ (c.val : ℤ)
      exact_mod_cast Nat.zero_le c.val
    · change ((c.val : ℕ) : ℤ) < (Θ₂ : ℤ)
      exact_mod_cast c.isLt
    · simpa [disagreementBonds, innerEnergyCellPositions, innerEnergyCellCube] using hy

private theorem innerEnergyBondSet_pairwiseDisjoint {n Θ₂ : ℕ+} (σ : Cube → Bool) :
    Pairwise (Function.onFun Disjoint (innerEnergyBondSet σ :
      InnerEnergyIndex n Θ₂ → Set Bond)) := by
  classical
  intro q q' hne
  refine Set.disjoint_left.mpr ?_
  intro b hb hb'
  rcases q with ⟨p, axis⟩
  rcases q' with ⟨p', axis'⟩
  simp only [innerEnergyBondSet, innerEnergyCellBonds, Set.mem_image] at hb hb'
  rcases hb with ⟨z, _, hleft⟩
  rcases hb' with ⟨z', _, hright⟩
  have heq : (innerEnergyCellCube p z, axis) =
      (innerEnergyCellCube p' z', axis') := hleft.trans hright.symm
  have haxis : axis = axis' := congrArg Prod.snd heq
  have hcube : innerEnergyCellCube p z = innerEnergyCellCube p' z' :=
    congrArg Prod.fst heq
  have hp₁ : p.1 = p'.1 := by
    apply Fin.ext
    have hval : (p.1.val : ℤ) = (p'.1.val : ℤ) := by
      simpa [innerEnergyCellCube, innerEnergyCanonicalSquare] using
        congrArg (fun c : Cube => c.1) hcube
    exact_mod_cast hval
  have hp₂ : p.2 = p'.2 := by
    apply Fin.ext
    have hval : (p.2.val : ℤ) = (p'.2.val : ℤ) := by
      simpa [innerEnergyCellCube, innerEnergyCanonicalSquare] using
        congrArg (fun c : Cube => c.2.2) hcube
    exact_mod_cast hval
  apply hne
  exact Prod.ext (Prod.ext hp₁ hp₂) haxis

private theorem innerEnergyCellBonds_sum_ncard {n Θ₂ : ℕ+} {σ : Cube → Bool}
    (hends : HasVerticalEnds (innerGasCoordinateSwap σ)) (p : Fin n × Fin Θ₂) :
    ∑ i : Fin 3, (innerEnergyCellBonds σ p i).ncard =
      dots (innerGasCoordinateSwap σ) (innerEnergyCanonicalSquare p) +
        ∑ j : Fin 2,
          (arrows (innerGasCoordinateSwap σ) (innerEnergyPositiveEdge p j).1
            (innerEnergyPositiveEdge p j).2 +
           arrows (innerGasCoordinateSwap σ) (innerEnergyPositiveEdge p j).2
            (innerEnergyPositiveEdge p j).1) := by
  rw [Fin.sum_univ_three]
  rw [innerEnergyCellBonds_ncard hends p 0,
    innerEnergyCellBonds_ncard hends p 1,
    innerEnergyCellBonds_ncard hends p 2,
    Fin.sum_univ_two]
  simp [innerEnergyPositiveEdge] <;> omega

private theorem innerRebasedEnergyBonds_ncard_eq_innerGasOrbitEnergy
    {n Θ₂ : ℕ+} {σ : Cube → Bool}
    (hends : HasVerticalEnds (innerGasCoordinateSwap σ)) :
    (innerRebasedEnergyBonds n Θ₂ σ).ncard =
      innerGasOrbitEnergy n Θ₂ (innerGasCoordinateSwap σ) := by
  classical
  rw [innerRebasedEnergyBonds_eq_iUnion]
  calc
    (⋃ q : InnerEnergyIndex n Θ₂, innerEnergyBondSet σ q).ncard =
        ∑ᶠ q : InnerEnergyIndex n Θ₂, (innerEnergyBondSet σ q).ncard :=
      Set.ncard_iUnion_of_finite
        (fun q => innerEnergyCellBonds_finite hends q.1 q.2)
        (innerEnergyBondSet_pairwiseDisjoint σ)
    _ = innerGasOrbitEnergy n Θ₂ (innerGasCoordinateSwap σ) := by
      simp only [finsum_eq_sum_of_fintype]
      rw [Fintype.sum_prod_type]
      change (∑ p : Fin n × Fin Θ₂, ∑ i : Fin 3,
        (innerEnergyCellBonds σ p i).ncard) = _
      calc
        _ = ∑ p : Fin n × Fin Θ₂,
            ∑ i : Fin 3, (innerEnergyCellBonds σ p i).ncard := by
              rfl
        _ = ∑ p : Fin n × Fin Θ₂,
            (dots (innerGasCoordinateSwap σ) (innerEnergyCanonicalSquare p) +
              ∑ j : Fin 2,
                (arrows (innerGasCoordinateSwap σ) (innerEnergyPositiveEdge p j).1
                  (innerEnergyPositiveEdge p j).2 +
                 arrows (innerGasCoordinateSwap σ) (innerEnergyPositiveEdge p j).2
                  (innerEnergyPositiveEdge p j).1)) := by
              apply Finset.sum_congr rfl
              intro p hp
              exact innerEnergyCellBonds_sum_ncard hends p
        _ = innerGasOrbitEnergy n Θ₂ (innerGasCoordinateSwap σ) := by
              simp only [innerGasOrbitEnergy]
              rw [Finset.sum_add_distrib]

private theorem innerGasCoordinateSwap_hasVerticalEnds {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    HasVerticalEnds (innerGasCoordinateSwap σ) := by
  intro x
  have hswap : fiber 2 (innerGasCoordinateSwap σ) (x.1, x.2, 0) =
      fiber 1 σ (x.1, 0, x.2) := by
    funext z
    rfl
  change HasEnds (fiber 2 (innerGasCoordinateSwap σ) (x.1, x.2, 0))
  rw [hswap]
  exact hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ 1 (x.1, 0, x.2)

/-- The frozen energy on the tilted cell equals the dot-and-arrow energy on one fundamental
rectangle of the inner quotient after swapping the sorting coordinate
(Lemma 3.15 [`lem:sos-inner-gas`]). -/
theorem isingEnergy_eq_innerGasOrbitEnergy
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.isingEnergy n σ =
      innerGasOrbitEnergy n Θ₂ (innerGasCoordinateSwap σ) := by
  rw [isingEnergy_eq_innerRebasedEnergyBonds_ncard n Θ₁ Θ₂ M σ hσ]
  exact innerRebasedEnergyBonds_ncard_eq_innerGasOrbitEnergy
    (innerGasCoordinateSwap_hasVerticalEnds hσ)

private noncomputable def innerEnergySiteArrows {n Θ₂ : ℕ+} (σ : Cube → Bool)
    (p : Fin n × Fin Θ₂) : ℕ :=
  ∑ j : Fin 2,
    (arrows σ (innerEnergyPositiveEdge p j).1 (innerEnergyPositiveEdge p j).2 +
      arrows σ (innerEnergyPositiveEdge p j).2 (innerEnergyPositiveEdge p j).1)

private theorem innerGasOrbitEnergy_eq_siteSum {n Θ₂ : ℕ+} (σ : Cube → Bool) :
    innerGasOrbitEnergy n Θ₂ σ =
      ∑ p : Fin n × Fin Θ₂,
        (dots σ (innerEnergyCanonicalSquare p) + innerEnergySiteArrows σ p) := by
  unfold innerGasOrbitEnergy innerEnergySiteArrows
  rw [← Finset.sum_add_distrib]

private theorem innerEnergyPositiveEdge_adj {n Θ₂ : ℕ+}
    (p : Fin n × Fin Θ₂) (j : Fin 2) :
    SqAdj (innerEnergyPositiveEdge p j).1 (innerEnergyPositiveEdge p j).2 := by
  fin_cases j <;> simp [innerEnergyPositiveEdge, SqAdj]

private theorem innerEnergyPositiveEdge_fst {n Θ₂ : ℕ+}
    (p : Fin n × Fin Θ₂) (j : Fin 2) :
    (innerEnergyPositiveEdge p j).1 = innerEnergyCanonicalSquare p := by
  by_cases hj : j.val = 0 <;> simp [innerEnergyPositiveEdge, hj]

private theorem innerEnergyPositiveEdge_eq_canonicalEdge {n Θ₂ : ℕ+}
    (p : Fin n × Fin Θ₂) (j : Fin 2) :
    innerEnergyPositiveEdge p j =
      (innerEnergyCanonicalSquare p,
        innerEnergyCanonicalSquare p + quotientDirectionVector j) := by
  fin_cases j <;> simp [innerEnergyPositiveEdge,
    innerEnergyCanonicalSquare, quotientDirectionVector, Prod.add_def]

/-- The quotient defect excess is the exact difference of dot-and-arrow energies on the inner
fundamental cell (Lemma 3.15 [`lem:sos-inner-gas`]). -/
theorem innerGas_quotientPreimageExcessOn_eq_orbitEnergy_sub
    (n Θ₁ Θ₂ : ℕ+) (h : QuotientPeriodicHeight (innerQuotientCarrier n Θ₁ Θ₂))
    (σ : Cube → Bool) (D : Set (TransverseQuotientSites (innerQuotientCarrier n Θ₁ Θ₂)))
    (hmod : IsQuotientModification (innerQuotientCarrier n Θ₁ Θ₂) σ h D) :
    quotientPreimageExcessOn (innerQuotientCarrier n Θ₁ Θ₂) σ D =
      innerGasOrbitEnergy n Θ₂ σ -
        innerGasOrbitEnergy n Θ₂ (sosSpin h.1) := by
  classical
  let Q := innerQuotientCarrier n Θ₁ Θ₂
  let e := innerEnergyCanonicalSiteEquiv n Θ₁ Θ₂
  have hpre : IsAdmissiblePreimage σ h.1 :=
    ⟨quotientModification_admissible hmod, hmod.2.2.1⟩
  have hnotSupportColumn {x : Square} (hx : x ∉ PlaneDiffSupport σ h.1) :
      column σ x = column (sosSpin h.1) x := by
    change ¬ column σ x ≠ column (sosSpin h.1) x at hx
    exact not_ne_iff.mp hx
  have hdotsOutside {x : Square} (hx : x ∉ PlaneDiffSupport σ h.1) :
      dots σ x = 1 := by
    have hcol := hnotSupportColumn hx
    have hdotEq : dots σ x = dots (sosSpin h.1) x := by
      unfold dots
      congr 1
      ext z
      simp [dotLevels, hcol]
    rw [hdotEq, dots_sosSpin]
  have hsiteSupport (p : Fin n × Fin Θ₂) :
      innerEnergyCanonicalSquare p ∈ PlaneDiffSupport σ h.1 ↔ e p ∈ D := by
    rw [hmod.2.2.2]
    simp [quotientSupportLift, e, innerEnergyCanonicalSiteEquiv,
      innerEnergyCanonicalSquare]
  have hhead (p : Fin n × Fin Θ₂) (j : Fin 2) :
      QuotientAddGroup.mk (innerEnergyPositiveEdge p j).2 =
        quotientEdgeHead (e p, j) := by
    fin_cases j
    · simp only [innerEnergyPositiveEdge, quotientDirectionVector, quotientEdgeHead]
      change QuotientAddGroup.mk
          ((innerEnergyCanonicalSquare p).1 + 1, (innerEnergyCanonicalSquare p).2) =
        e p + QuotientAddGroup.mk (1, 0)
      rw [show e p = QuotientAddGroup.mk (innerEnergyCanonicalSquare p) by rfl]
      rw [← QuotientAddGroup.mk_add]
      congr 1
    · simp only [innerEnergyPositiveEdge, quotientDirectionVector, quotientEdgeHead]
      change QuotientAddGroup.mk
          ((innerEnergyCanonicalSquare p).1, (innerEnergyCanonicalSquare p).2 + 1) =
        e p + QuotientAddGroup.mk (0, 1)
      rw [show e p = QuotientAddGroup.mk (innerEnergyCanonicalSquare p) by rfl]
      rw [← QuotientAddGroup.mk_add]
      congr 1
  have hedgeSupport (p : Fin n × Fin Θ₂) (j : Fin 2) :
      (innerEnergyPositiveEdge p j).2 ∈ PlaneDiffSupport σ h.1 ↔
        quotientEdgeHead (e p, j) ∈ D := by
    rw [hmod.2.2.2]
    simp [quotientSupportLift, hhead]
  have hdotPositive (x : Square) : 1 ≤ dots σ x := by
    rcases dots_odd σ hpre.1 x with ⟨k, hk⟩
    omega
  have hminZero (p : Fin n × Fin Θ₂) (j : Fin 2)
      (htouch : ¬ quotientEdgeTouchesSupport D (e p, j)) :
      arrMin σ (innerEnergyPositiveEdge p j) = 0 := by
    let x := (innerEnergyPositiveEdge p j).1
    let y := (innerEnergyPositiveEdge p j).2
    have hxout : x ∉ PlaneDiffSupport σ h.1 := by
      intro hx
      apply htouch
      have hx' := (hsiteSupport p).mp
        (innerEnergyPositiveEdge_fst p j ▸ (by simpa [x] using hx))
      exact Or.inl hx'
    have hyout : y ∉ PlaneDiffSupport σ h.1 := by
      intro hy
      apply htouch
      have hy' := (hedgeSupport p j).mp (by simpa [y] using hy)
      exact Or.inr hy'
    have hdx : x ∉ defectSupport σ := by
      intro hx
      have hd := hdotsOutside (by simpa [x] using hxout)
      change 1 < dots σ x at hx
      rw [hd] at hx
      omega
    have hdy : y ∉ defectSupport σ := by
      intro hy
      have hd := hdotsOutside (by simpa [y] using hyout)
      change 1 < dots σ y at hy
      rw [hd] at hy
      omega
    exact arrMin_eq_zero_of_not_defect σ h.1 hpre x y
      (innerEnergyPositiveEdge_adj p j) hdx hdy
  have hdotTerm (p : Fin n × Fin Θ₂) :
      ((if e p ∈ D then dots σ (innerEnergyCanonicalSquare p) - 1 else 0 : ℕ) : ℤ) =
        if e p ∈ D then (dots σ (innerEnergyCanonicalSquare p) : ℤ) - 1 else 0 := by
    by_cases hp : e p ∈ D
    · simp [hp, Nat.cast_sub (hdotPositive (innerEnergyCanonicalSquare p))]
    · have hxout : innerEnergyCanonicalSquare p ∉ PlaneDiffSupport σ h.1 :=
        fun hx => hp ((hsiteSupport p).mp hx)
      simp [hp, hdotsOutside hxout]
  have hdotSum :
      ((∑ p : Fin n × Fin Θ₂,
        if e p ∈ D then dots σ (innerEnergyCanonicalSquare p) - 1 else 0 : ℕ) : ℤ) =
      ∑ p : Fin n × Fin Θ₂,
        (if e p ∈ D then (dots σ (innerEnergyCanonicalSquare p) : ℤ) - 1 else 0) := by
    simp only [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact hdotTerm p
  have hedgeTermInt (p : Fin n × Fin Θ₂) (j : Fin 2) :
      (if quotientEdgeTouchesSupport D (e p, j) then
          (arrMin σ (innerEnergyCanonicalSquare p,
            innerEnergyCanonicalSquare p + quotientDirectionVector j) : ℤ) else 0) =
        (arrMin σ (innerEnergyPositiveEdge p j) : ℤ) := by
    by_cases ht : quotientEdgeTouchesSupport D (e p, j)
    · rw [innerEnergyPositiveEdge_eq_canonicalEdge]
      simp [ht]
    · have hzero := hminZero p j ht
      rw [innerEnergyPositiveEdge_eq_canonicalEdge] at hzero
      rw [innerEnergyPositiveEdge_eq_canonicalEdge]
      simp [ht, hzero]
  have hedgeTermCast (p : Fin n × Fin Θ₂) (j : Fin 2) :
      ((if quotientEdgeTouchesSupport D (e p, j) then
          arrMin σ (innerEnergyCanonicalSquare p,
            innerEnergyCanonicalSquare p + quotientDirectionVector j) else 0 : ℕ) : ℤ) =
        (arrMin σ (innerEnergyPositiveEdge p j) : ℤ) := by
    by_cases ht : quotientEdgeTouchesSupport D (e p, j)
    · rw [innerEnergyPositiveEdge_eq_canonicalEdge]
      simp [ht]
    · have hzero := hminZero p j ht
      rw [innerEnergyPositiveEdge_eq_canonicalEdge] at hzero
      rw [innerEnergyPositiveEdge_eq_canonicalEdge]
      simp [ht, hzero]
  have hedgeSumCast :
      ((∑ p : Fin n × Fin Θ₂, ∑ j : Fin 2,
        if quotientEdgeTouchesSupport D (e p, j) then
          arrMin σ (innerEnergyCanonicalSquare p,
            innerEnergyCanonicalSquare p + quotientDirectionVector j) else 0 : ℕ) : ℤ) =
        ∑ p : Fin n × Fin Θ₂, ∑ j : Fin 2,
          (arrMin σ (innerEnergyPositiveEdge p j) : ℤ) := by
    simp only [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro j hj
    exact hedgeTermCast p j
  have hExcessInt :
      (quotientPreimageExcessOn Q σ D : ℤ) =
        (∑ p : Fin n × Fin Θ₂,
          (if e p ∈ D then (dots σ (innerEnergyCanonicalSquare p) : ℤ) - 1 else 0)) +
          2 * (∑ p : Fin n × Fin Θ₂, ∑ j : Fin 2,
            (arrMin σ (innerEnergyPositiveEdge p j) : ℤ)) := by
    rw [innerGas_quotientPreimageExcessOn_eq_canonicalCell n Θ₁ Θ₂ σ hmod.1 D]
    rw [Nat.cast_add, Nat.cast_mul, hdotSum, hedgeSumCast]
    norm_num
  have hlocalArrows (p : Fin n × Fin Θ₂) :
      (innerEnergySiteArrows σ p : ℤ) -
          innerEnergySiteArrows (sosSpin h.1) p =
        2 * ∑ j : Fin 2, (arrMin σ (innerEnergyPositiveEdge p j) : ℤ) := by
    unfold innerEnergySiteArrows
    simp only [Nat.cast_sum]
    calc
      (∑ j : Fin 2,
          ((arrows σ (innerEnergyPositiveEdge p j).1 (innerEnergyPositiveEdge p j).2 : ℤ) +
            arrows σ (innerEnergyPositiveEdge p j).2 (innerEnergyPositiveEdge p j).1)) -
        (∑ j : Fin 2,
          ((arrows (sosSpin h.1) (innerEnergyPositiveEdge p j).1
              (innerEnergyPositiveEdge p j).2 : ℤ) +
            arrows (sosSpin h.1) (innerEnergyPositiveEdge p j).2
              (innerEnergyPositiveEdge p j).1)) =
        ∑ j : Fin 2, 2 * (arrMin σ (innerEnergyPositiveEdge p j) : ℤ) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          have hτ := arrows_add_arrows σ h.1 hpre
            (innerEnergyPositiveEdge p j).1 (innerEnergyPositiveEdge p j).2
            (innerEnergyPositiveEdge_adj p j)
          have hgraph := arrows_add_arrows (sosSpin h.1) h.1
            (isAdmissiblePreimage_sosSpin h.1)
            (innerEnergyPositiveEdge p j).1 (innerEnergyPositiveEdge p j).2
            (innerEnergyPositiveEdge_adj p j)
          have hzero : arrMin (sosSpin h.1) (innerEnergyPositiveEdge p j) = 0 := by
            apply arrMin_eq_zero_of_not_defect (sosSpin h.1) h.1
              (isAdmissiblePreimage_sosSpin h.1)
              (innerEnergyPositiveEdge p j).1 (innerEnergyPositiveEdge p j).2
              (innerEnergyPositiveEdge_adj p j)
            · simp [defectSupport, dots_sosSpin]
            · simp [defectSupport, dots_sosSpin]
          rw [hτ, hgraph, hzero]
          ring
      _ = 2 * ∑ j : Fin 2, (arrMin σ (innerEnergyPositiveEdge p j) : ℤ) := by
        rw [Finset.mul_sum]
  have hlocal (p : Fin n × Fin Θ₂) :
      ((dots σ (innerEnergyCanonicalSquare p) + innerEnergySiteArrows σ p : ℕ) : ℤ) -
        ((dots (sosSpin h.1) (innerEnergyCanonicalSquare p) +
          innerEnergySiteArrows (sosSpin h.1) p : ℕ) : ℤ) =
        (if e p ∈ D then (dots σ (innerEnergyCanonicalSquare p) : ℤ) - 1 else 0) +
          2 * ∑ j : Fin 2, (arrMin σ (innerEnergyPositiveEdge p j) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, dots_sosSpin]
    have harrows := hlocalArrows p
    have hdot :
        (dots σ (innerEnergyCanonicalSquare p) : ℤ) - 1 =
          (if e p ∈ D then (dots σ (innerEnergyCanonicalSquare p) : ℤ) - 1 else 0) := by
      by_cases hp : e p ∈ D
      · simp [hp]
      · have hxout : innerEnergyCanonicalSquare p ∉ PlaneDiffSupport σ h.1 :=
          fun hx => hp ((hsiteSupport p).mp hx)
        simp [hp, hdotsOutside hxout]
    calc
      (dots σ (innerEnergyCanonicalSquare p) : ℤ) +
          (innerEnergySiteArrows σ p : ℤ) -
          (1 + (innerEnergySiteArrows (sosSpin h.1) p : ℤ)) =
          ((dots σ (innerEnergyCanonicalSquare p) : ℤ) - 1) +
            ((innerEnergySiteArrows σ p : ℤ) -
              innerEnergySiteArrows (sosSpin h.1) p) := by ring
      _ = (if e p ∈ D then (dots σ (innerEnergyCanonicalSquare p) : ℤ) - 1 else 0) +
            2 * ∑ j : Fin 2, (arrMin σ (innerEnergyPositiveEdge p j) : ℤ) := by
            rw [harrows]
            conv_lhs => rw [hdot]
  have hEnergyInt :
      (innerGasOrbitEnergy n Θ₂ σ : ℤ) -
        (innerGasOrbitEnergy n Θ₂ (sosSpin h.1) : ℤ) =
      (∑ p : Fin n × Fin Θ₂,
        (if e p ∈ D then (dots σ (innerEnergyCanonicalSquare p) : ℤ) - 1 else 0)) +
        2 * (∑ p : Fin n × Fin Θ₂, ∑ j : Fin 2,
          (arrMin σ (innerEnergyPositiveEdge p j) : ℤ)) := by
    rw [innerGasOrbitEnergy_eq_siteSum, innerGasOrbitEnergy_eq_siteSum,
      Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    calc
      ∑ p : Fin n × Fin Θ₂,
        (((dots σ (innerEnergyCanonicalSquare p) + innerEnergySiteArrows σ p : ℕ) : ℤ) -
          ((dots (sosSpin h.1) (innerEnergyCanonicalSquare p) +
            innerEnergySiteArrows (sosSpin h.1) p : ℕ) : ℤ)) =
        ∑ p : Fin n × Fin Θ₂,
          ((if e p ∈ D then (dots σ (innerEnergyCanonicalSquare p) : ℤ) - 1 else 0) +
            2 * ∑ j : Fin 2, (arrMin σ (innerEnergyPositiveEdge p j) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact hlocal p
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp_rw [Finset.mul_sum]
  have hmainInt := hExcessInt.trans hEnergyInt.symm
  have hsumInt :
      (quotientPreimageExcessOn Q σ D : ℤ) +
        (innerGasOrbitEnergy n Θ₂ (sosSpin h.1) : ℤ) =
          (innerGasOrbitEnergy n Θ₂ σ : ℤ) := by
    omega
  have hsumNat : quotientPreimageExcessOn Q σ D +
      innerGasOrbitEnergy n Θ₂ (sosSpin h.1) = innerGasOrbitEnergy n Θ₂ σ := by
    exact_mod_cast hsumInt
  calc
    quotientPreimageExcessOn Q σ D =
        (quotientPreimageExcessOn Q σ D +
          innerGasOrbitEnergy n Θ₂ (sosSpin h.1)) -
          innerGasOrbitEnergy n Θ₂ (sosSpin h.1) := by omega
    _ = innerGasOrbitEnergy n Θ₂ σ -
          innerGasOrbitEnergy n Θ₂ (sosSpin h.1) := by rw [hsumNat]

/-- The quotient defect excess of a finite SOS preimage is its frozen `E₂` step excess, using
`TiltedIsing.isingEnergy` on the tilted period cell (Lemma 3.15 [`lem:sos-inner-gas`]). -/
theorem innerGas_stepExcess_eq_quotientPreimageExcessOn
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) (hH : tetris 0 H.1 = φ)
    (S : SosInnerFiber n Θ₁ Θ₂ M H) :
    (stepExcess n Θ₁ Θ₂ M S.1.1 S.1.2.1 1).1 =
      quotientPreimageExcessOn (innerQuotientCarrier n Θ₁ Θ₂)
        (innerGasCoordinateSwap S.1.1)
        (quotientFiberDefectSupport (innerQuotientCarrier n Θ₁ Θ₂)
          (innerReferenceHeight n Θ₁ Θ₂ M H)
          (innerGasCoordinateSwap_toQuotientOneStepFiber
            n Θ₁ Θ₂ M φ H hH S)) := by
  classical
  let Q := innerQuotientCarrier n Θ₁ Θ₂
  let h := innerReferenceHeight n Θ₁ Θ₂ M H
  let q := innerGasCoordinateSwap_toQuotientOneStepFiber n Θ₁ Θ₂ M φ H hH S
  let D := quotientFiberDefectSupport Q h q
  have hD : (quotientFiberDefectSupportFinset Q h q : Set
      (TransverseQuotientSites Q)) = D := by
    ext v
    simp [D, quotientFiberDefectSupportFinset]
  have hmod : IsQuotientModification Q (innerGasCoordinateSwap S.1.1) h D := by
    refine ⟨q.2.1, q.2.2.1, q.2.2.2, ?_⟩
    calc
      PlaneDiffSupport (innerGasCoordinateSwap S.1.1) h.1 =
          PlaneDiffSupport q.1 h.1 := rfl
      _ = quotientSupportLift Q
          (quotientFiberDefectSupportFinset Q h q : Set
            (TransverseQuotientSites Q)) := quotientFiberDefectSupport_lift Q h q
      _ = quotientSupportLift Q D := congrArg (quotientSupportLift Q) hD
  have hquot := innerGas_quotientPreimageExcessOn_eq_orbitEnergy_sub
    n Θ₁ Θ₂ h (innerGasCoordinateSwap S.1.1) D hmod
  have henergyS := isingEnergy_eq_innerGasOrbitEnergy n Θ₁ Θ₂ M
    S.1.1 S.1.2.1
  have henergyH := isingEnergy_eq_innerGasOrbitEnergy n Θ₁ Θ₂ M
    H.1 H.2.1
  have hgraph : innerGasCoordinateSwap H.1 = sosSpin h.1 := by
    rw [innerH_coordinateSwap_eq_graph n Θ₁ Θ₂ M H]
    rfl
  have hstep : (stepExcess n Θ₁ Θ₂ M S.1.1 S.1.2.1 1).1 +
      TiltedIsing.isingEnergy n H.1 = TiltedIsing.isingEnergy n S.1.1 := by
    have hs := (stepExcess n Θ₁ Θ₂ M S.1.1 S.1.2.1 1).2
    simpa [S.2] using hs
  change quotientPreimageExcessOn Q (innerGasCoordinateSwap S.1.1) D = _ at hquot
  change (stepExcess n Θ₁ Θ₂ M S.1.1 S.1.2.1 1).1 =
    quotientPreimageExcessOn Q (innerGasCoordinateSwap S.1.1) D
  rw [← hgraph, ← henergyH, ← henergyS] at hquot
  omega

end TiltedIsing.Impl.Sos

end

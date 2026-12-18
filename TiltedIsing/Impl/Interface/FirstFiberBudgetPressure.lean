-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryVerticalCutoff
public import TiltedIsing.Impl.Interface.FirstFiberHistoryReference
public import TiltedIsing.Impl.Interface.FirstFiberUniformBudget
public import TiltedIsing.Impl.Interface.ProjectionQuotientArea
public import TiltedIsing.Impl.Sos.FirstFiberPartition
public import TiltedIsing.Impl.Tetris.QuotientEnergyIdentity
import TiltedIsing.Impl.Tetris.QuotientPeriodicCounts
import TiltedIsing.Impl.Tetris.PolymerTorus
import Mathlib.Data.ZMod.Basic

/-! # First interface fiber: footprint budget and pressure

See the proof of Proposition 3.23 [`prop:interface-first-fiber`]. The patch estimate is the uniform first-fiber budget. The pressure
estimate is stated for the actual finite interface-to-SOS partition function, not for its
compatible-family gas representation.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical

noncomputable local instance firstFiberCylinderFintype (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Fintype (InterfaceCylinderConfig n Θ₁ Θ₂ M) :=
  (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype

noncomputable local instance firstFiberBubbleFreeFintype (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Fintype (BubbleFreeInterfaceConfig n Θ₁ Θ₂ M) := Fintype.ofFinite _

noncomputable local instance firstFiberTruncatedFintype (n Θ₁ Θ₂ : ℕ+)
    (M J : ℕ) (S : SosCylinderHeight n Θ₁ Θ₂ M) :
    Fintype (InterfaceToSosFiber n Θ₁ Θ₂ M J S) := Fintype.ofFinite _

private theorem firstFiber_torusResidues_ker (n : ℕ+) :
    (tiltedTorusResidues n).ker = tiltedTorusPeriodSubgroup n := by
  apply le_antisymm
  · intro x hx
    have hx' : ((x.1 : ZMod (n : ℕ)), (x.2 : ZMod (n : ℕ))) = (0, 0) := by
      simpa [tiltedTorusResidues] using hx
    have hx₁ : (x.1 : ZMod (n : ℕ)) = 0 := congrArg Prod.fst hx'
    have hx₂ : (x.2 : ZMod (n : ℕ)) = 0 := congrArg Prod.snd hx'
    obtain ⟨a, ha⟩ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x.1 (n : ℕ)).mp hx₁
    obtain ⟨b, hb⟩ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x.2 (n : ℕ)).mp hx₂
    change x ∈ Set.range (tiltedTorusPeriodMap n)
    refine ⟨(a, b), ?_⟩
    change tiltedTorusPeriodMap n (a, b) = x
    apply Prod.ext
    · dsimp [tiltedTorusPeriodMap]
      simpa [mul_comm] using ha.symm
    · dsimp [tiltedTorusPeriodMap]
      simpa [mul_comm] using hb.symm
  · intro x hx
    rcases hx with ⟨p, rfl⟩
    simp [tiltedTorusPeriodMap, tiltedTorusResidues]

private theorem firstFiber_torusResidues_surjective (n : ℕ+) :
    Function.Surjective (tiltedTorusResidues n) := by
  intro x
  rcases x with ⟨x, y⟩
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective y
  refine ⟨(a, b), ?_⟩
  ext <;> simp [tiltedTorusResidues, ha, hb]

private noncomputable def firstFiber_torusSiteResidueHom (n Θ₁ Θ₂ : ℕ+) :
    TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂) →+
      ZMod (n : ℕ) × ZMod (n : ℕ) :=
  QuotientAddGroup.lift (tiltedTorusPeriodSubgroup n) (tiltedTorusResidues n)
    (by rw [firstFiber_torusResidues_ker n])

private theorem firstFiber_torusSiteResidueHom_mk (n Θ₁ Θ₂ : ℕ+) (x : Square) :
    firstFiber_torusSiteResidueHom n Θ₁ Θ₂ (QuotientAddGroup.mk x) =
      tiltedTorusResidues n x := by
  change QuotientAddGroup.lift (tiltedTorusPeriodSubgroup n) (tiltedTorusResidues n)
      (by rw [firstFiber_torusResidues_ker n]) (QuotientAddGroup.mk x) = _
  rw [QuotientAddGroup.lift_mk']

private theorem firstFiber_torusSiteResidueHom_injective (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (firstFiber_torusSiteResidueHom n Θ₁ Θ₂) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := a.exists_rep
  obtain ⟨y, rfl⟩ := b.exists_rep
  have hxy : tiltedTorusResidues n x = tiltedTorusResidues n y := by
    simpa only [firstFiber_torusSiteResidueHom_mk] using hab
  have hmem : x - y ∈ tiltedTorusPeriodSubgroup n := by
    have hker : x - y ∈ (tiltedTorusResidues n).ker := by
      change tiltedTorusResidues n (x - y) = 0
      rw [map_sub, hxy, sub_self]
    rw [← firstFiber_torusResidues_ker n]
    exact hker
  exact QuotientAddGroup.eq_iff_sub_mem.mpr hmem

private theorem firstFiber_torusSiteResidueHom_surjective (n Θ₁ Θ₂ : ℕ+) :
    Function.Surjective (firstFiber_torusSiteResidueHom n Θ₁ Θ₂) := by
  intro y
  obtain ⟨x, hx⟩ := firstFiber_torusResidues_surjective n y
  refine ⟨QuotientAddGroup.mk x, ?_⟩
  rw [firstFiber_torusSiteResidueHom_mk]
  exact hx

private noncomputable def firstFiber_torusSiteResidueEquiv (n Θ₁ Θ₂ : ℕ+) :
    TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ≃
      ZMod (n : ℕ) × ZMod (n : ℕ) := by
  change (Square ⧸ tiltedTorusPeriodSubgroup n) ≃ _
  exact Equiv.ofBijective (firstFiber_torusSiteResidueHom n Θ₁ Θ₂)
    ⟨firstFiber_torusSiteResidueHom_injective n Θ₁ Θ₂,
      firstFiber_torusSiteResidueHom_surjective n Θ₁ Θ₂⟩

private noncomputable def firstFiber_torusSiteEquiv (n Θ₁ Θ₂ : ℕ+) :
    TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ≃ Fin n × Fin n :=
  (firstFiber_torusSiteResidueEquiv n Θ₁ Θ₂).trans
    ((ZMod.finEquiv (n : ℕ)).toEquiv.symm.prodCongr
      (ZMod.finEquiv (n : ℕ)).toEquiv.symm)

private theorem firstFiber_torusSiteResidueEquiv_mk (n Θ₁ Θ₂ : ℕ+)
    (x : Square) :
    firstFiber_torusSiteResidueEquiv n Θ₁ Θ₂ (QuotientAddGroup.mk x) =
      ((x.1 : ZMod (n : ℕ)), (x.2 : ZMod (n : ℕ))) := by
  change firstFiber_torusSiteResidueHom n Θ₁ Θ₂ (QuotientAddGroup.mk x) = _
  rw [firstFiber_torusSiteResidueHom_mk]
  rfl

private theorem firstFiber_finEquiv_symm_intCast (m : ℕ) [NeZero m] (p : Fin m) :
    (ZMod.finEquiv m).symm (((p.val : ℤ) : ZMod m)) = p := by
  apply (ZMod.finEquiv m).injective
  calc
    (ZMod.finEquiv m) ((ZMod.finEquiv m).symm (((p.val : ℤ) : ZMod m))) =
        ((p.val : ℤ) : ZMod m) := by simp
    _ = (ZMod.finEquiv m) p := by
      rw [Int.cast_natCast]
      have hval : (ZMod.finEquiv m p).val = p.val := by
        cases m with
        | zero => exact Fin.elim0 p
        | succ k => rfl
      rw [← hval]
      exact ZMod.natCast_zmod_val _

private theorem firstFiber_torusSiteEquiv_mk (n Θ₁ Θ₂ : ℕ+)
    (p : Fin n × Fin n) :
    firstFiber_torusSiteEquiv n Θ₁ Θ₂
      (QuotientAddGroup.mk (torusSquareRepresentative n p)) = p := by
  rw [firstFiber_torusSiteEquiv, Equiv.trans_apply,
    firstFiber_torusSiteResidueEquiv_mk]
  apply Prod.ext
  · exact firstFiber_finEquiv_symm_intCast (n : ℕ) p.1
  · exact firstFiber_finEquiv_symm_intCast (n : ℕ) p.2

private theorem firstFiber_sameSiteClass_period {n Θ₁ Θ₂ : ℕ+}
    {x y : Square}
    (hxy : (QuotientAddGroup.mk x : TransverseQuotientSites
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) = QuotientAddGroup.mk y) :
    ∃ p : (tiltedTorusQuotientCarrier n Θ₁ Θ₂).periods,
      x = y + (p.1 : Square) := by
  have hmem : x - y ∈ (tiltedTorusQuotientCarrier n Θ₁ Θ₂).periods :=
    QuotientAddGroup.eq_iff_sub_mem.mp hxy
  refine ⟨⟨x - y, hmem⟩, ?_⟩
  change x = y + (x - y)
  abel

private theorem firstFiber_dots_eq_of_sameSiteClass {n Θ₁ Θ₂ : ℕ+}
    (σ : Cube → Bool)
    (hσ : IsQuotientPeriodicConfig (tiltedTorusQuotientCarrier n Θ₁ Θ₂) σ)
    {x y : Square}
    (hxy : (QuotientAddGroup.mk x : TransverseQuotientSites
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) = QuotientAddGroup.mk y) :
    dots σ x = dots σ y := by
  obtain ⟨p, rfl⟩ := firstFiber_sameSiteClass_period hxy
  exact quotientConfig_dots_period _ σ hσ p y

private theorem firstFiber_arrMin_eq_of_sameSiteClass {n Θ₁ Θ₂ : ℕ+}
    (σ : Cube → Bool)
    (hσ : IsQuotientPeriodicConfig (tiltedTorusQuotientCarrier n Θ₁ Θ₂) σ)
    {x y : Square}
    (hxy : (QuotientAddGroup.mk x : TransverseQuotientSites
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) = QuotientAddGroup.mk y) (j : Fin 2) :
    arrMin σ (x, x + quotientDirectionVector j) =
      arrMin σ (y, y + quotientDirectionVector j) := by
  obtain ⟨p, rfl⟩ := firstFiber_sameSiteClass_period hxy
  have hforward := quotientConfig_arrows_period _ σ hσ p y
    (y + quotientDirectionVector j)
  have hbackward := quotientConfig_arrows_period _ σ hσ p
    (y + quotientDirectionVector j) y
  have hhead : y + quotientDirectionVector j + (p.1 : Square) =
      (y + (p.1 : Square)) + quotientDirectionVector j := by
    abel
  rw [hhead] at hforward hbackward
  simp [arrMin, hforward, hbackward]

/-- The quotient reference obtained from a fixed physical SOS cylinder surface. -/
noncomputable def interfaceFirstFiberReferenceHeight {n Θ₁ Θ₂ : ℕ+} (M : ℕ)
    (S : SosCylinderHeight n Θ₁ Θ₂ M) :
    QuotientPeriodicHeight (tiltedTorusQuotientCarrier n Θ₁ Θ₂) :=
  quotientHeightOfGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (sosSpin S.1) S.2.2
    (tiltedConfigs_quotientPhysicalPeriod
      (⟨sosSpin S.1, M, S.2.1⟩ : PeriodicTorusSurface n Θ₁ Θ₂))

/-- The quotient reference has exactly the source height on every physical column. -/
theorem interfaceFirstFiberReferenceHeight_eq {n Θ₁ Θ₂ : ℕ+} (M : ℕ)
    (S : SosCylinderHeight n Θ₁ Θ₂ M) :
    (interfaceFirstFiberReferenceHeight M S).1 = S.1 := by
  funext x
  change TiltedIsing.columnHeight (sosSpin S.1) x = S.1 x
  rw [← charge_column_eq_columnHeight]
  exact charge_graphColumn (S.1 x)

private theorem firstFiber_verticalDownPath {σ : Cube → Bool} (x : ℤ × ℤ) (z : ℤ)
    (m : ℕ) (htrue : ∀ j : ℕ, j ≤ m → σ (x.1, x.2, z - (j : ℤ)) = true) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧
      σ b = σ (x.1, x.2, z)) (x.1, x.2, z) (x.1, x.2, z - (m : ℤ)) := by
  induction m with
  | zero => simpa using (Relation.ReflTransGen.refl
      (r := fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ (x.1, x.2, z))
      (a := (x.1, x.2, z)))
  | succ m ih =>
      have hprev : ∀ j : ℕ, j ≤ m → σ (x.1, x.2, z - (j : ℤ)) = true := by
        intro j hj
        exact htrue j (by omega)
      have hpath := ih hprev
      have hstep : TiltedIsing.StarAdj (x.1, x.2, z - (m : ℤ))
          (x.1, x.2, z - ((m + 1 : ℕ) : ℤ)) := by
        have hz : z - ((m + 1 : ℕ) : ℤ) = z - (m : ℤ) - 1 := by push_cast; omega
        rw [hz]
        constructor
        · intro he
          have hez := congrArg (fun c : Cube => c.2.2) he
          have hne : z - (m : ℤ) ≠ z - (m : ℤ) - 1 := by omega
          exact hne hez
        · norm_num [TiltedIsing.StarAdj]
      have hspin : σ (x.1, x.2, z - ((m + 1 : ℕ) : ℤ)) =
          σ (x.1, x.2, z) := by
        calc
          _ = true := htrue (m + 1) (Nat.le_refl _)
          _ = _ := by simpa using (htrue 0 (by omega)).symm
      have hend : z - ((m + 1 : ℕ) : ℤ) = z - (m + 1 : ℤ) := by push_cast; rfl
      rw [hend]
      exact Relation.ReflTransGen.tail hpath ⟨hstep, hspin⟩

private theorem firstFiber_verticalUpPath {σ : Cube → Bool} (x : ℤ × ℤ) (z : ℤ)
    (m : ℕ) (hfalse : ∀ j : ℕ, j ≤ m → σ (x.1, x.2, z + (j : ℤ)) = false) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧
      σ b = σ (x.1, x.2, z)) (x.1, x.2, z) (x.1, x.2, z + (m : ℤ)) := by
  induction m with
  | zero => simpa using (Relation.ReflTransGen.refl
      (r := fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ (x.1, x.2, z))
      (a := (x.1, x.2, z)))
  | succ m ih =>
      have hprev : ∀ j : ℕ, j ≤ m → σ (x.1, x.2, z + (j : ℤ)) = false := by
        intro j hj
        exact hfalse j (by omega)
      have hpath := ih hprev
      have hstep : TiltedIsing.StarAdj (x.1, x.2, z + (m : ℤ))
          (x.1, x.2, z + ((m + 1 : ℕ) : ℤ)) := by
        have hz : z + ((m + 1 : ℕ) : ℤ) = z + (m : ℤ) + 1 := by push_cast; omega
        rw [hz]
        constructor
        · intro he
          have hez := congrArg (fun c : Cube => c.2.2) he
          have hne : z + (m : ℤ) ≠ z + (m : ℤ) + 1 := by omega
          exact hne hez
        · norm_num [TiltedIsing.StarAdj]
      have hspin : σ (x.1, x.2, z + ((m + 1 : ℕ) : ℤ)) =
          σ (x.1, x.2, z) := by
        calc
          _ = false := hfalse (m + 1) (Nat.le_refl _)
          _ = _ := by simpa using (hfalse 0 (by omega)).symm
      have hend : z + ((m + 1 : ℕ) : ℤ) = z + (m + 1 : ℤ) := by push_cast; rfl
      rw [hend]
      exact Relation.ReflTransGen.tail hpath ⟨hstep, hspin⟩

/-- A graph reference is bubble-free: every occupied cube can be followed vertically to the
bottom slab and every vacant cube vertically to the top slab. -/
private theorem firstFiber_graph_bubbleFree {n Θ₁ Θ₂ : ℕ+} (M : ℕ)
    (h : Square → ℤ) (hgraph : IsGraphConfiguration (sosSpin h)) :
    TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M (sosSpin h) := by
  intro c
  rcases c with ⟨x, y, z⟩
  let off : ℝ := ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
    ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))
  have hheight (v : Square) : TiltedIsing.columnHeight (sosSpin h) v = h v := by
    rw [← charge_column_eq_columnHeight]
    exact charge_graphColumn (h v)
  by_cases hc : (sosSpin h) (x, y, z) = true
  · have hz : z < h (x, y) := by
      have hg := hgraph (x, y) z
      rw [hheight] at hg
      have hdec : decide (z < h (x, y)) = true := by simpa [hc] using hg.symm
      exact of_decide_eq_true hdec
    let b : ℤ := Int.floor (-(M : ℝ) - off - 1)
    let d : ℤ := min z b
    have hdle : d ≤ z := min_le_left _ _
    have hbReal : (b : ℝ) ≤ -(M : ℝ) - off - 1 := by
      dsimp [b]
      exact Int.floor_le _
    have hbottom : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (x, y, d) := by
      unfold TiltedIsing.InBottomSlab
      have hdReal : (d : ℝ) ≤ b := by exact_mod_cast (min_le_right z b)
      dsimp [off] at hbReal ⊢
      linarith
    have hk : 0 ≤ z - d := by omega
    let m : ℕ := (z - d).toNat
    have hm : (m : ℤ) = z - d := by
      dsimp [m]
      exact Int.toNat_of_nonneg hk
    have hend : z - (m : ℤ) = d := by rw [hm]; omega
    have htrue (j : ℕ) (hj : j ≤ m) :
        (sosSpin h) (x, y, z - (j : ℤ)) = true := by
      have hjZ : (j : ℤ) ≤ (m : ℤ) := by exact_mod_cast hj
      have hlevel : d ≤ z - (j : ℤ) := by rw [← hend]; omega
      have hbelow : z - (j : ℤ) < h (x, y) := lt_of_le_of_lt (by omega) hz
      have hg := hgraph (x, y) (z - (j : ℤ))
      rw [hheight] at hg
      rw [hg]
      simp [hbelow]
    have hpath := firstFiber_verticalDownPath (σ := sosSpin h) (x, y) z m htrue
    rw [hend] at hpath
    exact ⟨(x, y, d), hpath, by simpa [hc] using hbottom⟩
  · have hz : h (x, y) ≤ z := by
      have hg := hgraph (x, y) z
      rw [hheight] at hg
      have hnot : ¬ z < h (x, y) := by
        intro hlt
        apply hc
        have hdec : decide (z < h (x, y)) = true := by simp [hlt]
        simpa [hdec] using hg.symm
      omega
    let b : ℤ := Int.ceil ((M : ℝ) - off + 1)
    let d : ℤ := max z b
    have hdge : z ≤ d := le_max_left _ _
    have hbReal : (M : ℝ) - off + 1 ≤ (b : ℝ) := by
      dsimp [b]
      exact Int.le_ceil _
    have htop : TiltedIsing.InTopSlab n Θ₁ Θ₂ M (x, y, d) := by
      unfold TiltedIsing.InTopSlab
      have hdReal : (b : ℝ) ≤ d := by exact_mod_cast (le_max_right z b)
      dsimp [off] at hbReal ⊢
      linarith
    have hk : 0 ≤ d - z := by omega
    let m : ℕ := (d - z).toNat
    have hm : (m : ℤ) = d - z := by
      dsimp [m]
      exact Int.toNat_of_nonneg hk
    have hend : z + (m : ℤ) = d := by rw [hm]; omega
    have hfalse (j : ℕ) (hj : j ≤ m) :
        (sosSpin h) (x, y, z + (j : ℤ)) = false := by
      have hjZ : (j : ℤ) ≤ (m : ℤ) := by exact_mod_cast hj
      have habove : h (x, y) ≤ z + (j : ℤ) := by omega
      have hg := hgraph (x, y) (z + (j : ℤ))
      rw [hheight] at hg
      have hnot : ¬ z + (j : ℤ) < h (x, y) := by omega
      rw [hg]
      simp [hnot]
    have hpath := firstFiber_verticalUpPath (σ := sosSpin h) (x, y) z m hfalse
    rw [hend] at hpath
    exact ⟨(x, y, d), hpath, by simpa [hc] using htop⟩

/-- A bubble-free finite-cylinder interface satisfies the no-bubble predicate on the covering
plane, with tails supplied by the corresponding fixed slab. -/
theorem interfaceBubbleFree_planeNoBubble {n Θ₁ Θ₂ : ℕ+} (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hB : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ) : PlaneNoBubble σ := by
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ 2
  have hbottom (d : Cube) (hd : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d) :
      InOccupiedLowerTail σ d := by
    rcases hσ with ⟨_, hbottom, _⟩
    refine ⟨(d.1, d.2.1), d.2.2 + 1, rfl, rfl, by omega, ?_⟩
    intro z hz
    have hzd : z ≤ d.2.2 := by omega
    have hslab : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (d.1, d.2.1, z) := by
      unfold TiltedIsing.InBottomSlab at *
      have hcast : (z : ℝ) ≤ d.2.2 := by exact_mod_cast hzd
      linarith
    exact hbottom _ hslab
  have htop (d : Cube) (hd : TiltedIsing.InTopSlab n Θ₁ Θ₂ M d) :
      InVacantUpperTail σ d := by
    rcases hσ with ⟨_, _, htop⟩
    refine ⟨(d.1, d.2.1), d.2.2, rfl, rfl, le_rfl, ?_⟩
    intro z hz
    have hslab : TiltedIsing.InTopSlab n Θ₁ Θ₂ M (d.1, d.2.1, z) := by
      unfold TiltedIsing.InTopSlab at *
      have hcast : (d.2.2 : ℝ) ≤ z := by exact_mod_cast hz
      linarith
    exact htop _ hslab
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact hends (x.1, x.2, 0)
  · intro c hc
    obtain ⟨d, hp, hd⟩ := bubbleFree_occupiedPath hB hc
    exact ⟨d, hp, hbottom d hd⟩
  · intro c hc
    obtain ⟨d, hp, hd⟩ := bubbleFree_vacantPath hB hc
    exact ⟨d, hp, htop d hd⟩

/-- The actual truncated third-stage interface fiber injects into the quotient one-step fiber.
The map forgets the finite cutoff only; it keeps periodicity, no-bubble, and the exact column
charges. -/
noncomputable def interfaceToSosFiber_quotientEmbedding {n Θ₁ Θ₂ : ℕ+}
    (M J : ℕ) (S : SosCylinderHeight n Θ₁ Θ₂ M) :
    InterfaceToSosFiber n Θ₁ Θ₂ M J S →
      QuotientOneStepFiber (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceFirstFiberReferenceHeight M S) := by
  classical
  intro I
  let σ : Cube → Bool := I.1.1
  let hcfg : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := I.1.1.2
  let Ps : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨σ, M, hcfg⟩
  have hcharge (x : Square) :
      charge (column σ x) = (interfaceFirstFiberReferenceHeight M S).1 x := by
    rw [interfaceFirstFiberReferenceHeight_eq]
    change charge (fiber 2 σ (x.1, x.2, 0)) = S.1 x
    calc
      charge (fiber 2 σ (x.1, x.2, 0)) =
          charge (fiber 2 (tetris 2 σ) (x.1, x.2, 0)) :=
        (tetris_preserves_charge 2 σ
          (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hcfg 2) (x.1, x.2, 0)).symm
      _ = charge (fiber 2 (sosSpin S.1) (x.1, x.2, 0)) := by rw [I.2.1]
      _ = S.1 x := charge_graphColumn (S.1 x)
  exact ⟨σ, ⟨fun p c =>
      tiltedConfigs_quotientPhysicalPeriod Ps p c,
    interfaceBubbleFree_planeNoBubble M σ hcfg I.1.2,
    hcharge⟩⟩

/-- The quotient embedding is injective because the subtype retains the actual finite-cylinder
configuration. -/
theorem interfaceToSosFiber_quotientEmbedding_injective {n Θ₁ Θ₂ : ℕ+}
    (M J : ℕ) (S : SosCylinderHeight n Θ₁ Θ₂ M) :
    Function.Injective (interfaceToSosFiber_quotientEmbedding M J S) := by
  intro I I' h
  have hspin : I.1.1.1 = I'.1.1.1 := congrArg
    (fun q : QuotientOneStepFiber (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (interfaceFirstFiberReferenceHeight M S) => q.1) h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact hspin

/-- The quotient-cell excess on the actual interface fiber is the torus excess from the frozen
physical energy definition. This is the energy bridge required to compare the actual partition
weights with the quotient one-step weights. -/
theorem interfaceToSosFiber_quotientExcess_eq_torusPreimageExcessOn
    {n Θ₁ Θ₂ : ℕ+} (M J : ℕ) (S : SosCylinderHeight n Θ₁ Θ₂ M)
    (I : InterfaceToSosFiber n Θ₁ Θ₂ M J S) :
    quotientFiberExcess (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceFirstFiberReferenceHeight M S)
        (interfaceToSosFiber_quotientEmbedding M J S I) =
      torusPreimageExcessOn n I.1.1.1 (PlaneDiffSupport I.1.1.1 S.1) := by
  classical
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let h := interfaceFirstFiberReferenceHeight M S
  let q := interfaceToSosFiber_quotientEmbedding M J S I
  let σ : Cube → Bool := I.1.1.1
  let D : Set (TransverseQuotientSites Q) := quotientFiberDefectSupport Q h q
  let Dplane : Set Square := PlaneDiffSupport σ S.1
  let E := firstFiber_torusSiteEquiv n Θ₁ Θ₂
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (QuotientEdgeOrbit Q) := inferInstance
  have hDfin : (quotientFiberDefectSupportFinset Q h q : Set
      (TransverseQuotientSites Q)) = quotientFiberDefectSupport Q h q := by
    ext v
    simp [quotientFiberDefectSupportFinset]
  have hsupport : Dplane = quotientSupportLift Q (D : Set
      (TransverseQuotientSites Q)) := by
    have hlift := quotientFiberDefectSupport_lift Q h q
    have hliftFin : PlaneDiffSupport σ h.1 =
        quotientSupportLift Q
          (quotientFiberDefectSupportFinset Q h q : Set (TransverseQuotientSites Q)) := by
      simpa [σ, q, interfaceToSosFiber_quotientEmbedding] using hlift
    have hliftD : PlaneDiffSupport σ h.1 =
        quotientSupportLift Q (D : Set (TransverseQuotientSites Q)) := by
      calc
        _ = quotientSupportLift Q
            (quotientFiberDefectSupportFinset Q h q : Set (TransverseQuotientSites Q)) :=
              hliftFin
        _ = quotientSupportLift Q (D : Set (TransverseQuotientSites Q)) := by
              simpa [D] using congrArg (quotientSupportLift Q) hDfin
    have hheight : h.1 = S.1 := interfaceFirstFiberReferenceHeight_eq M S
    have hplane : PlaneDiffSupport σ h.1 = PlaneDiffSupport σ S.1 :=
      congrArg (PlaneDiffSupport σ) hheight
    calc
      Dplane = PlaneDiffSupport σ S.1 := rfl
      _ = PlaneDiffSupport σ h.1 := hplane.symm
      _ = quotientSupportLift Q (D : Set _) := by simpa [σ, q] using hliftD
  have hfaceMem (x : Square) :
      QuotientAddGroup.mk x ∈ D ↔
        x ∈ Dplane := by
    rw [hsupport]
    rfl
  have hdotSum :
      (∑ v : TransverseQuotientSites Q,
        if v ∈ D then
          dots σ (quotientSiteRepresentative Q v) - 1 else 0) =
      ∑ p : Fin n × Fin n,
        if torusSquareRepresentative n p ∈ Dplane then
          dots σ (torusSquareRepresentative n p) - 1 else 0 := by
    apply Fintype.sum_equiv E
    intro v
    let p := E v
    have hclass : QuotientAddGroup.mk (torusSquareRepresentative n p) = v := by
      apply E.injective
      rw [firstFiber_torusSiteEquiv_mk]
    have hmem : v ∈ D ↔
        torusSquareRepresentative n p ∈ Dplane := by
      have hiff := hfaceMem (torusSquareRepresentative n p)
      rw [hclass] at hiff
      exact hiff
    have hrepClass : QuotientAddGroup.mk (quotientSiteRepresentative Q v) =
        QuotientAddGroup.mk (torusSquareRepresentative n p) :=
      (quotientSiteRepresentative_spec Q v).trans hclass.symm
    have hdots := firstFiber_dots_eq_of_sameSiteClass σ q.2.1 hrepClass
    by_cases hv : v ∈ D
    · simp [p, hv, hmem.mp hv, hdots]
    · have hnot : torusSquareRepresentative n p ∉ Dplane := by
        intro hp
        exact hv (hmem.mpr hp)
      simp [p, hv, hnot, hdots]
  have hedgeSum :
      (∑ e : QuotientEdgeOrbit Q,
        if quotientEdgeTouchesSupport D e then
          arrMin σ (quotientEdgeLift Q e) else 0) =
      ∑ pj : (Fin n × Fin n) × Fin 2,
        if (torusPositiveEdge pj.1 pj.2).1 ∈ Dplane ∨
            (torusPositiveEdge pj.1 pj.2).2 ∈ Dplane then
          arrMin σ (torusPositiveEdge pj.1 pj.2) else 0 := by
    let E' := E.prodCongr (Equiv.refl (Fin 2))
    apply Fintype.sum_equiv E'
    intro e
    rcases e with ⟨v, j⟩
    let p := E v
    have htail : QuotientAddGroup.mk (torusSquareRepresentative n p) = v := by
      apply E.injective
      rw [firstFiber_torusSiteEquiv_mk]
    have hedgerepr : torusPositiveEdge p j =
        (torusSquareRepresentative n p,
          torusSquareRepresentative n p + quotientDirectionVector j) := by
      fin_cases j <;> simp [torusPositiveEdge, torusSquareRepresentative,
        quotientDirectionVector, Prod.add_def]
    have hhead : QuotientAddGroup.mk (torusPositiveEdge p j).2 =
        quotientEdgeHead (v, j) := by
      rw [hedgerepr, QuotientAddGroup.mk_add, htail]
      rfl
    have htailMem : v ∈ D ↔
        (torusPositiveEdge p j).1 ∈ Dplane := by
      rw [← htail]
      have hrepr : (torusPositiveEdge p j).1 = torusSquareRepresentative n p := by
        fin_cases j <;> rfl
      rw [hrepr]
      exact hfaceMem _
    have hheadMem : quotientEdgeHead (v, j) ∈ D ↔
          (torusPositiveEdge p j).2 ∈ Dplane := by
      rw [← hhead]
      exact hfaceMem _
    have htouch : quotientEdgeTouchesSupport D (v, j) ↔
        ((torusPositiveEdge p j).1 ∈ Dplane ∨
          (torusPositiveEdge p j).2 ∈ Dplane) := by
      simp [quotientEdgeTouchesSupport, htailMem, hheadMem]
    have htailClass : (QuotientAddGroup.mk (quotientEdgeLift Q (v, j)).1 :
        TransverseQuotientSites Q) =
        QuotientAddGroup.mk (torusPositiveEdge p j).1 := by
      rw [show (torusPositiveEdge p j).1 = torusSquareRepresentative n p by
        fin_cases j <;> rfl]
      exact (quotientSiteRepresentative_spec Q v).trans htail.symm
    have hmin := firstFiber_arrMin_eq_of_sameSiteClass σ q.2.1 htailClass j
    have hEdgePair :
        ((torusPositiveEdge p j).1,
          (torusPositiveEdge p j).1 + quotientDirectionVector j) =
          torusPositiveEdge p j := by
      fin_cases j <;> rfl
    have hmin' : arrMin σ (quotientEdgeLift Q (v, j)) =
        arrMin σ (torusPositiveEdge p j) := by
      calc
        arrMin σ (quotientEdgeLift Q (v, j)) =
            arrMin σ ((quotientEdgeLift Q (v, j)).1,
              (quotientEdgeLift Q (v, j)).1 + quotientDirectionVector j) := rfl
        _ = arrMin σ (torusPositiveEdge p j) := by
          rw [hmin, hEdgePair]
    have hE' : E' (v, j) = (p, j) := by rfl
    by_cases ht : quotientEdgeTouchesSupport D (v, j)
    · simp [hE', ht, htouch.mp ht, hmin']
    · have hnot : ¬((torusPositiveEdge p j).1 ∈ Dplane ∨
          (torusPositiveEdge p j).2 ∈ Dplane) := by
        intro hfaces
        exact ht (htouch.mpr hfaces)
      simp [hE', ht, hnot, hmin']
  have hquotient : quotientPreimageExcessOn Q σ
      D =
      torusPreimageExcessOn n σ Dplane := by
    unfold quotientPreimageExcessOn torusPreimageExcessOn
    calc
      (∑ v : TransverseQuotientSites Q,
          if v ∈ D then
            dots σ (quotientSiteRepresentative Q v) - 1 else 0) +
          2 * (∑ e : QuotientEdgeOrbit Q,
            if quotientEdgeTouchesSupport D e then
              arrMin σ (quotientEdgeLift Q e) else 0) =
        (∑ p : Fin n × Fin n,
          if torusSquareRepresentative n p ∈ Dplane then
            dots σ (torusSquareRepresentative n p) - 1 else 0) +
          2 * (∑ pj : (Fin n × Fin n) × Fin 2,
            if (torusPositiveEdge pj.1 pj.2).1 ∈ Dplane ∨
                (torusPositiveEdge pj.1 pj.2).2 ∈ Dplane then
              arrMin σ (torusPositiveEdge pj.1 pj.2) else 0) := by
          rw [hdotSum, hedgeSum]
      _ = _ := by simp only [Fintype.sum_prod_type]
  have hfiber : quotientFiberExcess Q h q =
      quotientPreimageExcessOn Q σ D := by
    rfl
  calc
    quotientFiberExcess Q h q =
        quotientPreimageExcessOn Q σ D := hfiber
    _ = torusPreimageExcessOn n σ Dplane := hquotient
    _ = torusPreimageExcessOn n I.1.1.1 (PlaneDiffSupport I.1.1.1 S.1) := rfl

/-- On an actual finite-cylinder interface history, the quotient excess equals the physical
third-stage excess. The sorting energy inequality discharges the natural-subtraction condition in
the torus energy identity. -/
theorem interfaceToSosFiber_quotientExcess_eq_interfaceExcess
    {n Θ₁ Θ₂ : ℕ+} (M J : ℕ) (S : SosCylinderHeight n Θ₁ Θ₂ M)
    (I : InterfaceToSosFiber n Θ₁ Θ₂ M J S) :
    (quotientFiberExcess (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (interfaceFirstFiberReferenceHeight M S)
      (interfaceToSosFiber_quotientEmbedding M J S I) : ℝ) =
      interfaceToSosExcess n Θ₁ Θ₂ M I.1 S := by
  let σ : Cube → Bool := I.1.1.1
  let D : Set Square := PlaneDiffSupport σ S.1
  let q := interfaceToSosFiber_quotientEmbedding M J S I
  have hcharge (x : Square) : charge (column σ x) = S.1 x := by
    have hq := q.2.2.2 x
    calc
      charge (column σ x) = charge (column q.1 x) := rfl
      _ = (interfaceFirstFiberReferenceHeight M S).1 x := hq
      _ = S.1 x := congrFun (interfaceFirstFiberReferenceHeight_eq M S) x
  have hmod : IsTorusModification n Θ₁ Θ₂ M σ S.1 D := by
    refine ⟨I.1.1.2, I.1.2, hcharge, rfl⟩
  have henergyLe : TiltedIsing.isingEnergy n (sosSpin S.1) ≤
      TiltedIsing.isingEnergy n σ := by
    have h := isingEnergy_tetris_le n Θ₁ Θ₂ M σ I.1.1.2 2
    rw [I.2.1] at h
    exact h
  have htorus := torusPreimageExcessOn_eq_isingEnergy_sub
    n Θ₁ Θ₂ M S.1 σ D hmod
  have hcast : (torusPreimageExcessOn n σ D : ℝ) =
      (TiltedIsing.isingEnergy n σ : ℝ) -
        (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) := by
    rw [htorus, Nat.cast_sub henergyLe]
  have hbridge := interfaceToSosFiber_quotientExcess_eq_torusPreimageExcessOn
    M J S I
  have hcastBridge := congrArg (fun e : ℕ => (e : ℝ)) hbridge
  calc
    (quotientFiberExcess (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceFirstFiberReferenceHeight M S)
        (interfaceToSosFiber_quotientEmbedding M J S I) : ℝ) =
      (torusPreimageExcessOn n σ D : ℝ) := hcastBridge
    _ = (TiltedIsing.isingEnergy n σ : ℝ) -
        (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) := hcast
    _ = interfaceToSosExcess n Θ₁ Θ₂ M I.1 S := rfl

/-- The real finite-volume fiber partition function is exactly its nonnegative ENNReal sum.
This keeps the pressure statement tied to the actual `interfaceToSosFiberPartitionFunction`
(§3.3 [`sec:interface`]). -/
theorem interfaceToSosFiberPartitionFunction_eq_ennreal_sum
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (M J : ℕ)
    (S : SosCylinderHeight n Θ₁ Θ₂ M) :
    ENNReal.ofReal (interfaceToSosFiberPartitionFunction β n Θ₁ Θ₂ M J S) =
      ∑ I : InterfaceToSosFiber n Θ₁ Θ₂ M J S,
        ENNReal.ofReal
          (Real.exp (-β * interfaceToSosExcess n Θ₁ Θ₂ M I.1 S)) := by
  classical
  rw [interfaceToSosFiberPartitionFunction]
  exact ENNReal.ofReal_sum_of_nonneg (fun I _ => Real.exp_nonneg _)

/-- Conditional comparison with the unrestricted quotient fiber. The sole extra input is the
weight identity between the frozen finite-cell energy and the generic quotient excess; the source
node below must discharge this as a proved carrier bridge, not retain it as a hypothesis. -/
theorem interfaceToSosFiberPartitionFunctionENN_le_quotient_of_energyPreservation
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (M J : ℕ) (S : SosCylinderHeight n Θ₁ Θ₂ M)
    (hEnergy : ∀ I : InterfaceToSosFiber n Θ₁ Θ₂ M J S,
      (quotientFiberExcess (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceFirstFiberReferenceHeight M S)
        (interfaceToSosFiber_quotientEmbedding M J S I) : ℝ) =
        interfaceToSosExcess n Θ₁ Θ₂ M I.1 S) :
    ENNReal.ofReal (interfaceToSosFiberPartitionFunction β n Θ₁ Θ₂ M J S) ≤
      ∑' q : QuotientOneStepFiber (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          (interfaceFirstFiberReferenceHeight M S),
        ENNReal.ofReal (quotientFiberBoltzmannWeight β
          (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          (interfaceFirstFiberReferenceHeight M S) q) := by
  classical
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let h := interfaceFirstFiberReferenceHeight M S
  let g := interfaceToSosFiber_quotientEmbedding M J S
  let f : QuotientOneStepFiber Q h → ENNReal := fun q =>
    ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h q)
  have hsum :
      ENNReal.ofReal (interfaceToSosFiberPartitionFunction β n Θ₁ Θ₂ M J S) =
        ∑ I : InterfaceToSosFiber n Θ₁ Θ₂ M J S,
          ENNReal.ofReal
            (Real.exp (-β * interfaceToSosExcess n Θ₁ Θ₂ M I.1 S)) :=
    interfaceToSosFiberPartitionFunction_eq_ennreal_sum β M J S
  have hweights (I : InterfaceToSosFiber n Θ₁ Θ₂ M J S) :
      ENNReal.ofReal
          (Real.exp (-β * interfaceToSosExcess n Θ₁ Θ₂ M I.1 S)) = f (g I) := by
    simp [f, quotientFiberBoltzmannWeight, g, h, Q, hEnergy I]
  rw [hsum]
  calc
    _ = ∑ I : InterfaceToSosFiber n Θ₁ Θ₂ M J S, f (g I) := by
      apply Finset.sum_congr rfl
      intro I hI
      exact hweights I
    _ = ∑' I : InterfaceToSosFiber n Θ₁ Θ₂ M J S, f (g I) := by
      rw [tsum_fintype]
    _ ≤ ∑' q : QuotientOneStepFiber Q h, f q :=
      ENNReal.tsum_comp_le_tsum_of_injective
        (interfaceToSosFiber_quotientEmbedding_injective M J S) f

/-- Conditional pressure comparison for the actual finite interface fiber. The two premises are
precisely the quotient-energy bridge for each state and the reference-area identification; both
are proof obligations for the unconditional source declaration. -/
theorem interfaceToSosFiberPartitionFunction_pressure_upper_of_energyAndArea
    (hEnergy : ∀ (n Θ₁ Θ₂ : ℕ+) (M J : ℕ) (S : SosCylinderHeight n Θ₁ Θ₂ M)
      (I : InterfaceToSosFiber n Θ₁ Θ₂ M J S),
      (quotientFiberExcess (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceFirstFiberReferenceHeight M S)
        (interfaceToSosFiber_quotientEmbedding M J S I) : ℝ) =
        interfaceToSosExcess n Θ₁ Θ₂ M I.1 S)
    (hArea : ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (S : SosCylinderHeight n Θ₁ Θ₂ M),
      sosInnerReferenceArea (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceFirstFiberReferenceHeight M S) =
          TiltedIsing.isingEnergy n (sosSpin S.1)) :
    ∃ t₀ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M J : ℕ)
      (S : SosCylinderHeight n Θ₁ Θ₂ M), t₀ ≤ β →
      ENNReal.ofReal (interfaceToSosFiberPartitionFunction β n Θ₁ Θ₂ M J S) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) *
          (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ))) := by
  obtain ⟨t₀,C,hC,hquotient⟩ := quotientFiberBoltzmannENNReal_le_exp_innerArea
  refine ⟨t₀,C,hC,?_⟩
  intro β n Θ₁ Θ₂ M J S hβ
  have hle := interfaceToSosFiberPartitionFunctionENN_le_quotient_of_energyPreservation
    β M J S (hEnergy n Θ₁ Θ₂ M J S)
  have hup := hquotient β (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
    (interfaceFirstFiberReferenceHeight M S) hβ
  rw [hArea n Θ₁ Θ₂ M S] at hup
  exact hle.trans hup

/-- Pressure bound for the actual finite interface fiber. Its partition function is the `interfaceToSosFiberPartitionFunction`; the quotient one-step partition is only an upper-bound
tool. The right side uses the quotient reference plaquette area, the source's `A(S)`. -/
theorem interfaceToSosFiberPartitionFunction_pressure_upper_actual :
    ∃ t₀ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M J : ℕ)
      (S : SosCylinderHeight n Θ₁ Θ₂ M), t₀ ≤ β →
      interfaceToSosFiberPartitionFunction β n Θ₁ Θ₂ M J S ≤
        Real.exp (C * Real.exp (-β / 64) *
          (sosInnerReferenceArea (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            (interfaceFirstFiberReferenceHeight M S) : ℝ)) := by
  obtain ⟨t₀, C, hC, hquotient⟩ := quotientFiberBoltzmannENNReal_le_exp_innerArea
  refine ⟨t₀, C, hC, ?_⟩
  intro β n Θ₁ Θ₂ M J S hβ
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let h := interfaceFirstFiberReferenceHeight M S
  have hEnergy : ∀ I : InterfaceToSosFiber n Θ₁ Θ₂ M J S,
      (quotientFiberExcess Q h (interfaceToSosFiber_quotientEmbedding M J S I) : ℝ) =
        interfaceToSosExcess n Θ₁ Θ₂ M I.1 S := by
    intro I
    exact interfaceToSosFiber_quotientExcess_eq_interfaceExcess M J S I
  have hfinite := interfaceToSosFiberPartitionFunctionENN_le_quotient_of_energyPreservation
    β M J S hEnergy
  have hquot := hquotient β Q h hβ
  have hENN : ENNReal.ofReal
      (interfaceToSosFiberPartitionFunction β n Θ₁ Θ₂ M J S) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) *
          (sosInnerReferenceArea Q h : ℝ))) := hfinite.trans hquot
  have hexp : 0 ≤ Real.exp (C * Real.exp (-β / 64) *
      (sosInnerReferenceArea Q h : ℝ)) := Real.exp_nonneg _
  exact (ENNReal.ofReal_le_ofReal_iff hexp).mp hENN

private theorem firstFiber_sosSpin_antitone (h : Square → ℤ) :
    AntitoneIn 2 (sosSpin h) := by
  intro c
  rcases c with ⟨x, y, z⟩
  change decide (z + 1 < h (x, y)) ≤ decide (z < h (x, y))
  by_cases hz : z + 1 < h (x, y)
  · have hz' : z < h (x, y) := by omega
    simp [hz, hz']
  · simp [hz]

private theorem firstFiber_referenceCutoff {n Θ₁ Θ₂ : ℕ+} (M J : ℕ)
    (S : SosCylinderHeight n Θ₁ Θ₂ M) :
    FiberTruncation S.1 J (column (sosSpin S.1)) := by
  intro x k hk
  have hheight : TiltedIsing.columnHeight (sosSpin S.1) x = S.1 x := by
    rw [← charge_column_eq_columnHeight]
    exact charge_graphColumn (S.1 x)
  have hgraph := S.2.2 x k
  change (sosSpin S.1) (x.1, x.2, k) = decide (k < S.1 x)
  rw [hgraph, hheight]

/-- The reference graph itself is an admissible state in every finite third-stage cutoff. -/
private noncomputable def firstFiber_referenceState {n Θ₁ Θ₂ : ℕ+} (M J : ℕ)
    (S : SosCylinderHeight n Θ₁ Θ₂ M) : InterfaceToSosFiber n Θ₁ Θ₂ M J S := by
  have hbubble := firstFiber_graph_bubbleFree (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
    M S.1 S.2.2
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M (sosSpin S.1) S.2.1 2
  have hfixed := tetris_eq_self_of_antitone 2 (sosSpin S.1) hends
    (firstFiber_sosSpin_antitone S.1)
  exact ⟨⟨⟨sosSpin S.1, S.2.1⟩, hbubble⟩, hfixed,
    firstFiber_referenceCutoff M J S⟩

/-- The empty history contributes one to the actual interface fiber partition function. -/
theorem interfaceToSosFiberPartitionFunction_lower
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (M J : ℕ)
    (S : SosCylinderHeight n Θ₁ Θ₂ M) :
    1 ≤ interfaceToSosFiberPartitionFunction β n Θ₁ Θ₂ M J S := by
  let I₀ := firstFiber_referenceState M J S
  have hsum := interfaceToSosFiberPartitionFunction_eq_ennreal_sum β M J S
  have hzero : interfaceToSosExcess n Θ₁ Θ₂ M I₀.1 S = 0 := by
    simp [interfaceToSosExcess, I₀, firstFiber_referenceState]
  have hweight : ENNReal.ofReal
      (Real.exp (-β * interfaceToSosExcess n Θ₁ Θ₂ M I₀.1 S)) = 1 := by
    rw [hzero]
    simp
  have hENN : ENNReal.ofReal 1 ≤
      ENNReal.ofReal (interfaceToSosFiberPartitionFunction β n Θ₁ Θ₂ M J S) := by
    rw [hsum]
    have hnonneg (I : InterfaceToSosFiber n Θ₁ Θ₂ M J S) :
        0 ≤ ENNReal.ofReal
          (Real.exp (-β * interfaceToSosExcess n Θ₁ Θ₂ M I.1 S)) := by
      positivity
    calc
      ENNReal.ofReal 1 = ENNReal.ofReal
          (Real.exp (-β * interfaceToSosExcess n Θ₁ Θ₂ M I₀.1 S)) := by
            simpa using hweight.symm
      _ ≤ ∑ I : InterfaceToSosFiber n Θ₁ Θ₂ M J S,
          ENNReal.ofReal
            (Real.exp (-β * interfaceToSosExcess n Θ₁ Θ₂ M I.1 S)) := by
          exact Finset.single_le_sum (s := Finset.univ)
            (f := fun I : InterfaceToSosFiber n Θ₁ Θ₂ M J S =>
              ENNReal.ofReal
                (Real.exp (-β * interfaceToSosExcess n Θ₁ Θ₂ M I.1 S)))
            (fun I hI => hnonneg I) (Finset.mem_univ I₀)
  have hnonneg : 0 ≤ interfaceToSosFiberPartitionFunction β n Θ₁ Θ₂ M J S := by
    unfold interfaceToSosFiberPartitionFunction
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hENN

/-- Uniform footprint budget in the actual interface gas. The physical SOS reference is
constructed from the finite-cylinder surface, and the constants precede all reference data (the proof of Proposition 3.23 [`prop:interface-first-fiber`]). -/
theorem interfaceFirstFiber_footprintBudget :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ (t : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
      (S : SosCylinderHeight n Θ₁ Θ₂ M), t₀ ≤ t →
      ∀ W : Finset (QuotientReferenceFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceFirstFiberReferenceHeight M S)),
        interfaceFirstBudgetSum t (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          (interfaceFirstFiberReferenceHeight M S) W ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.card : ℝ))) := by
  obtain ⟨C,t₀,hC,h⟩ := interfacePositiveBudget_uniformFirstFiber
  exact ⟨C,t₀,hC,fun t n Θ₁ Θ₂ M S ht W =>
    h t ht (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (interfaceFirstFiberReferenceHeight M S) W⟩

/-- The first interface fiber has the source footprint budget and pressure bounds
(the proof of Proposition 3.23 [`prop:interface-first-fiber`]).

* There are absolute `C` and `t₀`, with `C > 0`, before the reference cylinder and every
  other datum.
* The universal `t` binder is the source's sufficiently large inverse temperature.
* `W` ranges over every finite set of reference plaquettes, represented by quotient reference
  faces; the first conjunct is the footprint-restricted compatible-family budget.
* The second conjunct is the pressure lower and upper bound for the actual finite
  interface-to-SOS partition function, for every cutoff `J`. The special cutoff `2*M+5`
  contains every state: the source truncates outside distance `J` from the reference height
  (§2.2 [`sec:enumeration`]), and `interfaceVerticalCutoff_of_slab` derives this value from the finite
  cylinder slab constraints. `sosInnerReferenceArea` represents `A(S)`.

The source hypotheses, quantifier order, and conclusions appear respectively in the absence of
premises, the displayed binder order, and the two displayed conjuncts. -/
theorem interfaceFirstFiber_footprintBudgetAndPressure :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ (t : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
      (S : SosCylinderHeight n Θ₁ Θ₂ M), t₀ ≤ t →
      (∀ W : Finset (QuotientReferenceFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          (interfaceFirstFiberReferenceHeight M S)),
        interfaceFirstBudgetSum t (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          (interfaceFirstFiberReferenceHeight M S) W ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.card : ℝ)))) ∧
      ∀ J, 1 ≤ interfaceToSosFiberPartitionFunction t n Θ₁ Θ₂ M J S ∧
        interfaceToSosFiberPartitionFunction t n Θ₁ Θ₂ M J S ≤
          Real.exp (C * Real.exp (-t / 64) *
            (sosInnerReferenceArea (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
              (interfaceFirstFiberReferenceHeight M S) : ℝ)) := by
  obtain ⟨Cb, tb, hCb, hbudget⟩ := interfaceFirstFiber_footprintBudget
  obtain ⟨tp, Cp, hCp, hpressure⟩ :=
    interfaceToSosFiberPartitionFunction_pressure_upper_actual
  let C : ℝ := Cb + Cp
  let t₀ : ℝ := max tb tp
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, t₀, hC, ?_⟩
  intro t n Θ₁ Θ₂ M S ht
  have htB : tb ≤ t := (le_max_left _ _).trans ht
  have htP : tp ≤ t := (le_max_right _ _).trans ht
  refine ⟨?_, ?_⟩
  · intro W
    have hbase := hbudget t n Θ₁ Θ₂ M S htB W
    have hcoef : Cb ≤ C := by dsimp [C]; linarith
    have hfactor : 0 ≤ Real.exp (-t / 64) * (W.card : ℝ) := by positivity
    have harg : Cb * Real.exp (-t / 64) * (W.card : ℝ) ≤
        C * Real.exp (-t / 64) * (W.card : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hcoef hfactor]
    exact hbase.trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr harg))
  · intro J
    refine ⟨interfaceToSosFiberPartitionFunction_lower t M J S, ?_⟩
    have hbase := hpressure t n Θ₁ Θ₂ M J S htP
    have hcoef : Cp ≤ C := by dsimp [C]; linarith
    have hfactor : 0 ≤ Real.exp (-t / 64) *
        (sosInnerReferenceArea (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          (interfaceFirstFiberReferenceHeight M S) : ℝ) := by positivity
    have harg : Cp * Real.exp (-t / 64) *
        (sosInnerReferenceArea (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          (interfaceFirstFiberReferenceHeight M S) : ℝ) ≤
        C * Real.exp (-t / 64) *
          (sosInnerReferenceArea (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            (interfaceFirstFiberReferenceHeight M S) : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hcoef hfactor]
    exact hbase.trans (Real.exp_le_exp.mpr harg)

end TiltedIsing.Impl.Interface

end

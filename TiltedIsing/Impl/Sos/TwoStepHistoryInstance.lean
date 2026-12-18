-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryFootprint
public import TiltedIsing.Impl.Sos.TwoStepHistoryAdmissibility
public import TiltedIsing.Impl.Tetris.SortingIteration
public import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! Non-vacuity witness: an explicit `twoStepHistory` with a NONEMPTY outer defect family (n = 2, Θ₁ = 1, Θ₂ = 2,
cutoff 4; one outer x₁-defect on a single quotient square — the smallest possible, since for n = 1 periodicity and
the charge condition force H = φ), a nonempty history footprint of its component, and an application of
`twoStepHistory_perDefectAdmissibility_iff`. -/

@[expose] public section

open TiltedIsing TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge

namespace Wit

/-- Reference height -/
def hRef (a b : ℤ) : ℤ := -b - a / 2
/-- Defect modification -/
def dlt (a b : ℤ) : ℤ := if b % 2 = 0 then (if a % 2 = 0 then 1 else -1) else 0
def hDef (a b : ℤ) : ℤ := hRef a b + dlt a b

def phiS : Cube → Bool := fun c => decide (c.2.2 < hRef c.1 c.2.1)
def HS : Cube → Bool := fun c => decide (c.2.2 < hDef c.1 c.2.1)

lemma bottom_iff (M : ℕ) (c : Cube) :
    InBottomSlab 2 1 2 M c ↔ 4 * c.2.2 + 2 * c.1 + 4 * c.2.1 + 4 * (M : ℤ) + 5 < 0 := by
  unfold InBottomSlab
  have : (((1:ℕ+):ℕ):ℝ) = 1 := by norm_num
  have h2 : (((2:ℕ+):ℕ):ℝ) = 2 := by norm_num
  simp only [this, h2]
  constructor
  · intro h
    have : (4 * c.2.2 + 2 * c.1 + 4 * c.2.1 + 4 * (M : ℤ) + 5 : ℝ) < 0 := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have h' : (4 * c.2.2 + 2 * c.1 + 4 * c.2.1 + 4 * (M : ℤ) + 5 : ℝ) < 0 := by exact_mod_cast h
    push_cast at h'
    linarith

lemma top_iff (M : ℕ) (c : Cube) :
    InTopSlab 2 1 2 M c ↔ 4 * (M : ℤ) - 2 * c.1 - 4 * c.2.1 - 5 < 4 * c.2.2 := by
  unfold InTopSlab
  have : (((1:ℕ+):ℕ):ℝ) = 1 := by norm_num
  have h2 : (((2:ℕ+):ℕ):ℝ) = 2 := by norm_num
  simp only [this, h2]
  constructor
  · intro h
    have : (4 * (M:ℝ) - 2 * c.1 - 4 * c.2.1 - 5 : ℝ) < 4 * c.2.2 := by linarith
    exact_mod_cast this
  · intro h
    have h' : (4 * (M:ℝ) - 2 * c.1 - 4 * c.2.1 - 5 : ℝ) < 4 * c.2.2 := by exact_mod_cast h
    linarith

/-- General graph surface with heights within 1 of the reference is periodic-tilted for M=4 and bubble free -/
lemma graph_mem (g : ℤ → ℤ → ℤ)
    (hper1 : ∀ a b, g (a + 2) b = g a b - 1) (hper2 : ∀ a b, g a (b + 2) = g a b - 2)
    (hlo : ∀ a b, hRef a b - 1 ≤ g a b) (hhi : ∀ a b, g a b ≤ hRef a b + 1) :
    (fun c : Cube => decide (c.2.2 < g c.1 c.2.1)) ∈ tiltedConfigs 2 1 2 4 := by
  refine ⟨fun c => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · refine ⟨?_, ?_⟩
    · have := hper1 c.1 c.2.1
      simp only [Nat.cast_ofNat, PNat.val_ofNat, Nat.cast_one]
      simp [this]
    · have := hper2 c.1 c.2.1
      simp only [Nat.cast_ofNat, PNat.val_ofNat, Nat.cast_one]
      simp [this]
  · rw [bottom_iff] at hc
    have := hlo c.1 c.2.1
    unfold hRef at this
    simp only [decide_eq_true_eq]
    omega
  · rw [top_iff] at hc
    have := hhi c.1 c.2.1
    unfold hRef at this
    simp only [decide_eq_false_iff_not, not_lt]
    omega


lemma bubble (g : ℤ → ℤ → ℤ)
    (hlo : ∀ a b, hRef a b - 1 ≤ g a b) (hhi : ∀ a b, g a b ≤ hRef a b + 1) :
    IsBubbleFree 2 1 2 4 (fun c : Cube => decide (c.2.2 < g c.1 c.2.1)) := by
  intro c
  obtain ⟨a, b, z⟩ := c
  by_cases hc : z < g a b
  · have hσ : (fun c : Cube => decide (c.2.2 < g c.1 c.2.1)) (a, b, z) = true := by simpa using hc
    have path : ∀ k : ℕ, Relation.ReflTransGen
        (fun x y => StarAdj x y ∧ (fun c : Cube => decide (c.2.2 < g c.1 c.2.1)) y =
          (fun c : Cube => decide (c.2.2 < g c.1 c.2.1)) (a, b, z)) (a, b, z) (a, b, z - k) := by
      intro k
      induction k with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        refine ih.tail ⟨⟨?_, ?_⟩, ?_⟩
        · intro h; have := congrArg (fun x : Cube => x.2.2) h; simp at this
        · simp
        · simp only [hσ]; simp only [decide_eq_true_eq]; omega
    refine ⟨(a, b, z - ((4 * z + 2 * a + 4 * b + 4 * 4 + 6).toNat : ℕ)), path _, ?_⟩
    rw [hσ]; simp only [if_true]
    rw [bottom_iff]
    have := hlo a b
    unfold hRef at this
    simp only
    omega
  · have hc' : g a b ≤ z := not_lt.mp hc
    have hσ : (fun c : Cube => decide (c.2.2 < g c.1 c.2.1)) (a, b, z) = false := by simpa using hc'
    have path : ∀ k : ℕ, Relation.ReflTransGen
        (fun x y => StarAdj x y ∧ (fun c : Cube => decide (c.2.2 < g c.1 c.2.1)) y =
          (fun c : Cube => decide (c.2.2 < g c.1 c.2.1)) (a, b, z)) (a, b, z) (a, b, z + k) := by
      intro k
      induction k with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        refine ih.tail ⟨⟨?_, ?_⟩, ?_⟩
        · intro h; have := congrArg (fun x : Cube => x.2.2) h; simp at this
        · simp
        · simp only [hσ]; simp only [decide_eq_false_iff_not, not_lt]; omega
    refine ⟨(a, b, z + ((4 * 4 - 2 * a - 4 * b - 5 - 4 * z + 1).toNat : ℕ)), path _, ?_⟩
    rw [hσ]; simp only [Bool.false_eq_true, if_false]
    rw [top_iff]
    have := hhi a b
    unfold hRef at this
    simp only
    omega


lemma dec_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : decide p ≤ decide q := by
  by_cases hp : p
  · simp [hp, h hp]
  · simp [hp]

abbrev gr (g : ℤ → ℤ → ℤ) : Cube → Bool := fun c => decide (c.2.2 < g c.1 c.2.1)

lemma gr_anti2 (g : ℤ → ℤ → ℤ) : AntitoneIn 2 (gr g) := by
  intro c
  simp only [gr, stepCube, setCubeCoord, cubeCoord]
  exact dec_le (fun h => by omega)

lemma gr_anti0 (g : ℤ → ℤ → ℤ) (hg : ∀ a b, g (a + 1) b ≤ g a b) : AntitoneIn 0 (gr g) := by
  intro c
  simp only [gr, stepCube, setCubeCoord, cubeCoord]
  exact dec_le (fun h => by have := hg c.1 c.2.1; omega)

lemma gr_anti1 (g : ℤ → ℤ → ℤ) (hg : ∀ a b, g a (b + 1) ≤ g a b) : AntitoneIn 1 (gr g) := by
  intro c
  simp only [gr, stepCube, setCubeCoord, cubeCoord]
  exact dec_le (fun h => by have := hg c.1 c.2.1; omega)

lemma colHeight_gr (g : ℤ → ℤ → ℤ) (x : ℤ × ℤ) : columnHeight (gr g) x = g x.1 x.2 := by
  rw [← charge_column_eq_columnHeight]
  exact charge_graphColumn (g x.1 x.2)

lemma gr_hmsos (g : ℤ → ℤ → ℤ) (hg : ∀ a b, g a (b + 1) ≤ g a b) : IsHMSOSSurface (gr g) := by
  refine ⟨fun x z => ?_, fun a b => ?_⟩
  · rw [colHeight_gr]
  · rw [colHeight_gr, colHeight_gr]; exact hg a b

lemma hRef_anti0 : ∀ a b, hRef (a + 1) b ≤ hRef a b := by intro a b; unfold hRef; omega
lemma hRef_anti1 : ∀ a b, hRef a (b + 1) ≤ hRef a b := by intro a b; unfold hRef; omega
lemma hDef_anti1 : ∀ a b, hDef a (b + 1) ≤ hDef a b := by
  intro a b; simp only [hDef, hRef, dlt]; split_ifs <;> omega

lemma hRef_per1 : ∀ a b, hRef (a + 2) b = hRef a b - 1 := by intro a b; unfold hRef; omega
lemma hRef_per2 : ∀ a b, hRef a (b + 2) = hRef a b - 2 := by intro a b; unfold hRef; omega
lemma hDef_per1 : ∀ a b, hDef (a + 2) b = hDef a b - 1 := by
  intro a b; simp only [hDef, hRef, dlt]; split_ifs <;> omega
lemma hDef_per2 : ∀ a b, hDef a (b + 2) = hDef a b - 2 := by
  intro a b; simp only [hDef, hRef, dlt]; split_ifs <;> omega
lemma hDef_lo : ∀ a b, hRef a b - 1 ≤ hDef a b := by
  intro a b; simp only [hDef, dlt]; split_ifs <;> omega
lemma hDef_hi : ∀ a b, hDef a b ≤ hRef a b + 1 := by
  intro a b; simp only [hDef, dlt]; split_ifs <;> omega

lemma charge_swap (a : ℤ) :
    charge (fun z => decide (z < a - 1 ∨ z = a)) = a := by
  unfold charge
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hA : {z : ℤ | 0 ≤ z ∧ decide (z < a - 1 ∨ z = a) = true} = ∅ := by
      ext z; simp; omega
    have hB : {z : ℤ | z < 0 ∧ decide (z < a - 1 ∨ z = a) = false} =
        ↑((Finset.Ico (a - 1) 0).erase a) := by
      ext z; simp; omega
    rw [hA, hB, Set.ncard_coe_finset, Finset.card_erase_of_mem (by simp only [Finset.mem_Ico]; omega)]
    simp only [Set.ncard_empty, Int.card_Ico]
    omega
  · subst ha
    have hA : {z : ℤ | 0 ≤ z ∧ decide (z < 0 - 1 ∨ z = 0) = true} = ↑({0} : Finset ℤ) := by
      ext z; simp; omega
    have hB : {z : ℤ | z < 0 ∧ decide (z < 0 - 1 ∨ z = 0) = false} = ↑({-1} : Finset ℤ) := by
      ext z; simp; omega
    rw [hA, hB, Set.ncard_coe_finset, Set.ncard_coe_finset]
    simp
  · have hA : {z : ℤ | 0 ≤ z ∧ decide (z < a - 1 ∨ z = a) = true} =
        ↑(Finset.Ico 0 (a - 1) ∪ {a}) := by
      ext z; simp; omega
    have hB : {z : ℤ | z < 0 ∧ decide (z < a - 1 ∨ z = a) = false} = ∅ := by
      ext z; simp; omega
    rw [hA, hB, Set.ncard_coe_finset, Finset.card_union_of_disjoint (by simp)]
    simp only [Set.ncard_empty, Int.card_Ico, Finset.card_singleton]
    omega


lemma HS_eq : HS = gr hDef := rfl
lemma phiS_eq : phiS = gr hRef := rfl

lemma ends_gr0 (g : ℤ → ℤ → ℤ) (hlo : ∀ a b, hRef a b - 1 ≤ g a b)
    (hhi : ∀ a b, g a b ≤ hRef a b + 1) : HasFiberEnds 0 (gr g) := by
  intro c
  have hf : fiber 0 (gr g) c = fun z => decide (c.2.2 < g z c.2.1) := rfl
  rw [hf]
  refine ⟨⟨2 * (-c.2.1 - c.2.2 - 1), fun z hz => ?_⟩, ⟨2 * (-c.2.1 - c.2.2 + 1), fun z hz => ?_⟩⟩
  · have := hlo z c.2.1; unfold hRef at this; simp only [decide_eq_true_eq]; omega
  · have := hhi z c.2.1; unfold hRef at this; simp only [decide_eq_false_iff_not, not_lt]; omega

lemma tetris_HS : tetris 0 HS = phiS := by
  have hends := ends_gr0 hRef (fun a b => by omega) (fun a b => by omega)
  have h1 : tetris 0 phiS = phiS :=
    tetris_eq_self_of_antitone 0 phiS hends (gr_anti0 hRef hRef_anti0)
  funext c
  rw [← h1]
  have hH : tetris 0 HS c = decide (c.1 < charge (fiber 0 HS c)) := rfl
  have hP : tetris 0 phiS c = decide (c.1 < charge (fiber 0 phiS c)) := rfl
  rw [hH, hP]
  congr 2
  have hfH : fiber 0 HS c = fun z => decide (c.2.2 < hDef z c.2.1) := rfl
  have hfP : fiber 0 phiS c = fun z => decide (c.2.2 < hRef z c.2.1) := rfl
  rw [hfH, hfP]
  by_cases hb : c.2.1 % 2 = 0
  · have e1 : (fun z => decide (c.2.2 < hRef z c.2.1)) =
        fun z => decide (z < 2 * (-c.2.1 - c.2.2)) := by
      funext z; refine decide_eq_decide.mpr ?_; simp only [hRef]; constructor <;> intro h <;> omega
    have e2 : (fun z => decide (c.2.2 < hDef z c.2.1)) =
        fun z => decide (z < 2 * (-c.2.1 - c.2.2) - 1 ∨ z = 2 * (-c.2.1 - c.2.2)) := by
      funext z; refine decide_eq_decide.mpr ?_; simp only [hDef, hRef, dlt, hb, if_true]
      split_ifs <;> constructor <;> intro h <;> omega
    rw [e1, e2, charge_swap, charge_graphColumn]
  · have e : (fun z => decide (c.2.2 < hDef z c.2.1)) = fun z => decide (c.2.2 < hRef z c.2.1) := by
      funext z; simp [hDef, dlt, hb]
    rw [e]


lemma ends_gr1 (g : ℤ → ℤ → ℤ) (hlo : ∀ a b, hRef a b - 1 ≤ g a b)
    (hhi : ∀ a b, g a b ≤ hRef a b + 1) : HasFiberEnds 1 (gr g) := by
  intro c
  have hf : fiber 1 (gr g) c = fun z => decide (c.2.2 < g c.1 z) := rfl
  rw [hf]
  refine ⟨⟨-c.2.2 - c.1 / 2 - 2, fun z hz => ?_⟩, ⟨-c.2.2 - c.1 / 2 + 2, fun z hz => ?_⟩⟩
  · have := hlo c.1 z; unfold hRef at this; simp only [decide_eq_true_eq]; omega
  · have := hhi c.1 z; unfold hRef at this; simp only [decide_eq_false_iff_not, not_lt]; omega

lemma tetris1_HS : tetris 1 HS = HS :=
  tetris_eq_self_of_antitone 1 HS (ends_gr1 hDef hDef_lo hDef_hi) (gr_anti1 hDef hDef_anti1)

lemma phiS_mem : phiS ∈ tiltedConfigs 2 1 2 4 :=
  graph_mem hRef hRef_per1 hRef_per2 (fun a b => by omega) (fun a b => by omega)
lemma HS_mem : HS ∈ tiltedConfigs 2 1 2 4 :=
  graph_mem hDef hDef_per1 hDef_per2 hDef_lo hDef_hi
lemma HS_bubble : IsBubbleFree 2 1 2 4 HS := bubble hDef hDef_lo hDef_hi

def phiP : PeriodicTorusSurface 2 1 2 := ⟨phiS, 4, phiS_mem⟩

lemma phiS_monotone : IsMonotoneSurface phiS :=
  ⟨gr_anti0 hRef hRef_anti0, gr_anti1 hRef hRef_anti1, gr_anti2 hRef⟩

lemma range_mem (v : Square) : v ∈ (axisPeriodMap 2 1 2 0).range ↔ v.1 % 2 = 0 := by
  constructor
  · rintro ⟨⟨p1, p2⟩, rfl⟩
    simp [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods]
  · intro h
    refine ⟨(-v.2 - v.1, v.1 / 2), ?_⟩
    simp only [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods]
    ext <;> simp [axisPlanePoint] <;> omega

lemma mk_eq_iff (x y : Square) :
    (QuotientAddGroup.mk x : AxisSquareTorus 2 1 2 0) = QuotientAddGroup.mk y ↔
      x.1 % 2 = y.1 % 2 := by
  rw [QuotientAddGroup.eq, range_mem]
  simp only [Prod.fst_add, Prod.fst_neg]
  omega

def Dsup : Set (AxisSquareTorus 2 1 2 0) := {q | ∃ x : Square, QuotientAddGroup.mk x = q ∧ x.1 % 2 = 0}

lemma mem_Dsup (x : Square) : (QuotientAddGroup.mk x : AxisSquareTorus 2 1 2 0) ∈ Dsup ↔ x.1 % 2 = 0 := by
  constructor
  · rintro ⟨y, hy, hy2⟩
    have := (mk_eq_iff y x).1 hy
    omega
  · intro h; exact ⟨x, rfl, h⟩

lemma supportLift_eq : axisDefectSupport 0 HS phiS = axisSupportLift 0 Dsup := by
  ext v
  simp only [axisSupportLift, Set.mem_preimage]
  rw [mem_Dsup]
  simp only [axisDefectSupport, axisDefectSupport.axisFiber, axisDefectSupport.axisFiberBase,
    Set.mem_setOf_eq]
  have hfH : fiber 0 HS (0, v.1, v.2) = fun z => decide (v.2 < hDef z v.1) := rfl
  have hfP : fiber 0 phiS (0, v.1, v.2) = fun z => decide (v.2 < hRef z v.1) := rfl
  rw [hfH, hfP]
  constructor
  · intro h
    by_contra hb
    apply h
    funext z
    refine decide_eq_decide.mpr ?_
    simp only [hDef, dlt, hb, if_false]
    omega
  · intro hb h
    have := congrFun h (2 * (-v.1 - v.2) - 1)
    simp only [hDef, hRef, dlt, hb, if_true, decide_eq_decide] at this
    split_ifs at this <;> (have := decide_eq_decide.mp this; omega)

def dOut : AxisTorusDefect 2 1 2 0 phiS where
  configuration := HS
  support := Dsup
  periodicBubbleFree := ⟨4, HS_mem, HS_bubble⟩
  tetrisImage := tetris_HS
  supportLiftEq := supportLift_eq
  connected := by
    rintro q r ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    have : (QuotientAddGroup.mk x : AxisSquareTorus 2 1 2 0) = QuotientAddGroup.mk y :=
      (mk_eq_iff x y).2 (by omega)
    rw [this]


lemma sepOut : AxisDefectFamilySeparated ({dOut} : Finset (AxisTorusDefect 2 1 2 0 phiS)) := by
  intro d hd e he hne
  simp only [Finset.mem_singleton] at hd he
  exact absurd (hd.trans he.symm) hne

lemma HS_patch : HS = combineAxisDefectFamily 2 1 2 0 phiP.1 {dOut} sepOut := by
  funext c
  unfold combineAxisDefectFamily
  dsimp only
  split
  · rename_i h
    have key : ∀ (hU : ∃! d, d ∈ ({dOut} : Finset (AxisTorusDefect 2 1 2 0 phiS)) ∧
        (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus 2 1 2 0) ∈ d.support),
        (Classical.choose hU).configuration c = HS c := by
      intro hU
      have := (Classical.choose_spec hU).1.1
      rw [Finset.mem_singleton.1 this]
      rfl
    exact (key _).symm
  · rename_i h
    have hodd : c.2.1 % 2 ≠ 0 := by
      intro hc
      exact h ⟨dOut, Finset.mem_singleton_self _,
        (mem_Dsup (axisPlanePoint 0 c)).2 (by simpa [axisPlanePoint] using hc)⟩
    show HS c = phiS c
    simp [HS, phiS, hDef, dlt, hodd]


lemma sepIn : AxisDefectFamilySeparated (∅ : Finset (AxisTorusDefect 2 1 2 1 HS)) := by
  intro d hd; simp at hd

lemma HS_patch2 : HS = combineAxisDefectFamily 2 1 2 1 HS ∅ sepIn := by
  funext c
  unfold combineAxisDefectFamily
  dsimp only
  split
  · rename_i h; obtain ⟨d, hd, _⟩ := h; simp at hd
  · rfl

def hist : twoStepHistory 2 1 2 phiP phiS_monotone where
  outerDefects := {dOut}
  outerSupportsNonempty := by
    intro d hd
    rw [Finset.mem_singleton.1 hd]
    exact ⟨QuotientAddGroup.mk (0, 0), (0, 0), rfl, rfl⟩
  outerSeparated := sepOut
  intermediate := HS
  intermediatePeriodic := ⟨4, HS_mem⟩
  intermediateHmsos := gr_hmsos hDef hDef_anti1
  intermediateIsPatch := HS_patch
  outerTetris := tetris_HS
  innerDefects := ∅
  innerSupportsNonempty := by intro d hd; simp at hd
  innerSeparated := sepIn
  finalSurface := HS
  finalPeriodic := ⟨4, HS_mem⟩
  finalSos := gr_anti2 hDef
  finalIsPatch := HS_patch2
  innerTetris := tetris1_HS

/-- The outer defect as an element of the history's outer family -/
def aOut : HistoryOuterDefect hist := ⟨dOut, Finset.mem_singleton_self _⟩

def compC : (historyOverlapGraph hist).ConnectedComponent :=
  (historyOverlapGraph hist).connectedComponentMk (Sum.inl aOut)

lemma footprint_nonempty : (historyFootprint hist compC).Nonempty := by
  -- face: bond (1,0,-1) in direction 0
  refine ⟨(((1, 0, -1), 0), phiS (1, 0, -1)), ?_⟩
  simp only [historyFootprint, Set.mem_iUnion]
  refine ⟨Sum.inl aOut, ?_, ?_⟩
  · show Sum.inl aOut ∈ ((historyOverlapGraph hist).connectedComponentMk (Sum.inl aOut)).supp
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
  · show _ ∈ historyOuterFootprint hist aOut
    have hmem : ∀ x : Square, x.1 % 2 = 0 → x ∈ nbhd2 (axisSupportLift 0 Dsup) := by
      intro x hx
      refine mem_nbhd2_of_sqStarDist_le (a := x) ?_ ?_
      · exact (mem_Dsup x).2 hx
      · simp [sqStarDist_eq_supDist]
    refine ⟨⟨?_, rfl⟩, ?_, ?_⟩
    · show phiS (1, 0, -1) ≠ phiS ((1, 0, -1) + unitVec 0)
      simp [phiS, hRef, unitVec]
    · exact hmem _ (by simp [axisPlanePoint])
    · exact hmem _ (by simp [axisPlanePoint, unitVec])

theorem adm : (IsHMSOSSurface hist.intermediate ∧ IsSosInputSurface hist.finalSurface) ↔
      ((∀ d ∈ hist.outerDefects, IsHMSOSSurface d.configuration) ∧
        (∀ d ∈ hist.innerDefects, IsSosInputSurface d.configuration)) := twoStepHistory_perDefectAdmissibility_iff phiP phiS_monotone hist.outerDefects
  hist.outerSeparated hist.intermediate hist.intermediatePeriodic hist.intermediateIsPatch
  hist.innerDefects hist.innerSeparated hist.finalSurface hist.finalIsPatch


end Wit

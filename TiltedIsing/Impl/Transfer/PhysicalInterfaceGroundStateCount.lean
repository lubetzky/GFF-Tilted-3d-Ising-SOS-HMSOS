-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceTranslations
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceRootedFiniteness
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceOrbitCorrespondence
public import TiltedIsing.Impl.Tetris.QuotientActivity

/-! # Zero-excess interface strip prerequisites

The source identifies the zero-excess rooted interfaces with monotone
interfaces and counts them by the common volume-strip argument,
the proof of Proposition 6.19 [`prop:physical-interface-law`]. This module proves an excess split and
restricts the vertical strip equivalence to zero excess; these are prerequisites
for that count.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer.SosSorting
noncomputable section

private theorem physicalInterface_graph_verticalDownPath {σ : Cube → Bool}
    (x : ℤ × ℤ) (z : ℤ) (m : ℕ)
    (htrue : ∀ j : ℕ, j ≤ m → σ (x.1, x.2, z - (j : ℤ)) = true) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧
      σ b = σ (x.1, x.2, z)) (x.1, x.2, z)
      (x.1, x.2, z - (m : ℤ)) := by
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
      have hspin : σ (x.1, x.2, z - ((m + 1 : ℕ) : ℤ)) = σ (x.1, x.2, z) := by
        calc
          _ = true := htrue (m + 1) (Nat.le_refl _)
          _ = _ := by simpa using (htrue 0 (by omega)).symm
      have hend : z - ((m + 1 : ℕ) : ℤ) = z - (m + 1 : ℤ) := by push_cast; rfl
      rw [hend]
      exact Relation.ReflTransGen.tail hpath ⟨hstep, hspin⟩

private theorem physicalInterface_graph_verticalUpPath {σ : Cube → Bool}
    (x : ℤ × ℤ) (z : ℤ) (m : ℕ)
    (hfalse : ∀ j : ℕ, j ≤ m → σ (x.1, x.2, z + (j : ℤ)) = false) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧
      σ b = σ (x.1, x.2, z)) (x.1, x.2, z)
      (x.1, x.2, z + (m : ℤ)) := by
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
      have hspin : σ (x.1, x.2, z + ((m + 1 : ℕ) : ℤ)) = σ (x.1, x.2, z) := by
        calc
          _ = false := hfalse (m + 1) (Nat.le_refl _)
          _ = _ := by simpa using (hfalse 0 (by omega)).symm
      have hend : z + ((m + 1 : ℕ) : ℤ) = z + (m + 1 : ℤ) := by push_cast; rfl
      rw [hend]
      exact Relation.ReflTransGen.tail hpath ⟨hstep, hspin⟩

theorem physicalInterface_graph_bubbleFree {n Θ₁ Θ₂ : ℕ+} (M : ℕ)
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
    have hpath := physicalInterface_graph_verticalDownPath (σ := sosSpin h)
      (x, y) z m htrue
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
    have hpath := physicalInterface_graph_verticalUpPath (σ := sosSpin h)
      (x, y) z m hfalse
    rw [hend] at hpath
    exact ⟨(x, y, d), hpath, by simpa [hc] using htop⟩

/-- The physical interface excess `E(I)=A(I)-N₀`, with `A(I)` the Ising bond
count in one horizontal period cell and `N₀=torusArea n Θ₁ Θ₂`.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceExcessEnergy {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : ℝ :=
  (TiltedIsing.isingEnergy n I.1 : ℝ) - (torusArea n Θ₁ Θ₂ : ℝ)

/-- Split the physical excess into the area drop at the third sorting stage
and the excess of its SOS height. This is the energy decomposition used to
restrict the strip correspondence to the zero-excess stratum.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceExcessEnergy_split {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    physicalInterfaceExcessEnergy I.1 =
      ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n (tetris 2 I.1.1) : ℝ)) +
        (physicalHmsosExcessEnergy n Θ₁ Θ₂
          (physicalInterfaceRootThirdStageSos I).1 : ℝ) := by
  obtain ⟨K, hK, _⟩ := I.1.2
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K I.1.1 hK 2
  have hgraph : tetris 2 I.1.1 =
      sosSpin (physicalInterfaceRootThirdStageSos I).1 := by
    have hsorted := tetris_vertical_graph I.1.1 hends
    funext c
    rcases c with ⟨x,y,z⟩
    exact hsorted (x,y) z
  have hEgraphZ := physicalGraph_isingEnergy n
    (physicalInterfaceRootThirdStageSos I).1
  have hspinGraph : occupiedCubeConfiguration
      (physicalInterfaceRootThirdStageSos I).1 =
        sosSpin (physicalInterfaceRootThirdStageSos I).1 := rfl
  rw [hspinGraph] at hEgraphZ
  have hEgraph :
      (TiltedIsing.isingEnergy n
        (sosSpin (physicalInterfaceRootThirdStageSos I).1) : ℝ) =
        ((n : ℕ) : ℝ)^2 +
          (TiltedIsing.sosEnergy n
            (physicalInterfaceRootThirdStageSos I).1 : ℝ) := by
    exact_mod_cast hEgraphZ
  have hbase := physicalHmsosExcessEnergy_add_base n Θ₁ Θ₂
    (physicalInterfaceRootThirdStageSos I).1
  have hbaseR :
      (physicalHmsosExcessEnergy n Θ₁ Θ₂
        (physicalInterfaceRootThirdStageSos I).1 : ℝ) +
        ((n : ℕ) : ℝ) *
          (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) =
        (TiltedIsing.sosEnergy n
          (physicalInterfaceRootThirdStageSos I).1 : ℝ) := by
    exact_mod_cast hbase
  have hgraphExcess :
      (TiltedIsing.isingEnergy n (tetris 2 I.1.1) : ℝ) -
        (torusArea n Θ₁ Θ₂ : ℝ) =
        (physicalHmsosExcessEnergy n Θ₁ Θ₂
          (physicalInterfaceRootThirdStageSos I).1 : ℝ) := by
    rw [hgraph]
    rw [hEgraph]
    simp [torusArea]
    linarith
  unfold physicalInterfaceExcessEnergy
  rw [← hgraphExcess]
  ring

/-- Zero physical excess forces both the third-stage SOS excess and the
vertical sorting area drop to vanish. This is the zero-stratum identification
before converting its cardinality to the matching carrier.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceExcessEnergy_zero_iff {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    physicalInterfaceExcessEnergy I.1 = 0 ↔
      (TiltedIsing.isingEnergy n I.1.1 =
          TiltedIsing.isingEnergy n (tetris 2 I.1.1) ∧
        physicalHmsosExcessEnergy n Θ₁ Θ₂
          (physicalInterfaceRootThirdStageSos I).1 = 0) := by
  obtain ⟨K, hK, _⟩ := I.1.2
  have hdrop : (0 : ℝ) ≤
      (TiltedIsing.isingEnergy n I.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n (tetris 2 I.1.1) : ℝ) := by
    have hle := isingEnergy_tetris_le n Θ₁ Θ₂ K I.1.1 hK 2
    exact sub_nonneg.mpr (by exact_mod_cast hle)
  have hSperiod : (physicalInterfaceRootThirdStageSos I).1 ∈ fGamma n Θ₁ Θ₂ :=
    (physicalInterfaceRootThirdStageSos I).2.2
  rcases eq_physical_sos_excess n Θ₁ Θ₂
      (physicalInterfaceRootThirdStageSos I).1 hSperiod with
    ⟨_, hpositive, _, _⟩
  have hSnonneg : 0 ≤ (physicalHmsosExcessEnergy n Θ₁ Θ₂
      (physicalInterfaceRootThirdStageSos I).1 : ℝ) := by
    have hsum : 0 ≤ 2 *
        (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
          (physicalHmsosPositivePart
              (physicalHmsosGradient (physicalInterfaceRootThirdStageSos I).1 0 (i,j)) +
            physicalHmsosPositivePart
              (physicalHmsosGradient (physicalInterfaceRootThirdStageSos I).1 1 (i,j)))) := by
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro i hi
      apply Finset.sum_nonneg
      intro j hj
      apply add_nonneg <;>
        unfold physicalHmsosPositivePart <;> exact le_max_right _ _
    have hSint : 0 ≤ physicalHmsosExcessEnergy n Θ₁ Θ₂
        (physicalInterfaceRootThirdStageSos I).1 := by
      rw [hpositive]
      exact hsum
    exact_mod_cast hSint
  constructor
  · intro hzero
    rw [physicalInterfaceExcessEnergy_split] at hzero
    have hdrop0 : (TiltedIsing.isingEnergy n I.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n (tetris 2 I.1.1) : ℝ) = 0 := by
      nlinarith
    have hS0 : (physicalHmsosExcessEnergy n Θ₁ Θ₂
        (physicalInterfaceRootThirdStageSos I).1 : ℝ) = 0 := by
      nlinarith
    have hleNat : TiltedIsing.isingEnergy n (tetris 2 I.1.1) ≤
        TiltedIsing.isingEnergy n I.1.1 := by
      exact isingEnergy_tetris_le n Θ₁ Θ₂ K I.1.1 hK 2
    have hsubcast :
        ((TiltedIsing.isingEnergy n I.1.1 -
          TiltedIsing.isingEnergy n (tetris 2 I.1.1) : ℕ) : ℝ) = 0 := by
      rw [Nat.cast_sub hleNat]
      exact hdrop0
    have hsub0 : TiltedIsing.isingEnergy n I.1.1 -
        TiltedIsing.isingEnergy n (tetris 2 I.1.1) = 0 := by
      exact_mod_cast hsubcast
    have hleReverse : TiltedIsing.isingEnergy n I.1.1 ≤
        TiltedIsing.isingEnergy n (tetris 2 I.1.1) :=
      Nat.sub_eq_zero_iff_le.mp hsub0
    constructor
    · exact Nat.le_antisymm hleReverse hleNat
    · exact_mod_cast hS0
  · rintro ⟨hdrop0, hS0⟩
    rw [physicalInterfaceExcessEnergy_split]
    have hdropEqR : (TiltedIsing.isingEnergy n I.1.1 : ℝ) =
        (TiltedIsing.isingEnergy n (tetris 2 I.1.1) : ℝ) := by
      exact_mod_cast hdrop0
    have hdropR : (TiltedIsing.isingEnergy n I.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n (tetris 2 I.1.1) : ℝ) = 0 := by
      rw [hdropEqR]
      ring
    have hSR : (physicalHmsosExcessEnergy n Θ₁ Θ₂
        (physicalInterfaceRootThirdStageSos I).1 : ℝ) = 0 := by
      exact_mod_cast hS0
    rw [hdropR, hSR]
    ring

/-- A zero-excess rooted interface has a monotone third-stage SOS height.
This is the height-side part of the zero-excess restriction used in the
ground-state count. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceGroundState_thirdStage_monotone
    {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (hE : physicalInterfaceExcessEnergy I.1 = 0) :
    physicalSosMonotone (physicalInterfaceRootThirdStageSos I).1 := by
  have hsplit := physicalInterfaceExcessEnergy_zero_iff I
  have hSzero := (hsplit.mp hE).2
  obtain ⟨_, _, _, hmono⟩ := eq_physical_sos_excess n Θ₁ Θ₂
    (physicalInterfaceRootThirdStageSos I).1
    (physicalInterfaceRootThirdStageSos I).2.2
  exact hmono.mp hSzero

/-- A zero-energy state in the unbounded first interface fiber is the reference graph itself.
This is the fiber rigidity needed to restrict the full history correspondence to ground states.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem unboundedInterfaceSosFiber_zeroEnergy_eq_reference
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} (S : SosCylinderHeight n Θ₁ Θ₂ M)
    (I : UnboundedInterfaceSosFiber S)
    (hE : (TiltedIsing.isingEnergy n I.1.1 : ℝ) -
      (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) = 0) :
    I.1.1 = sosSpin S.1 := by
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let h := interfaceFirstFiberReferenceHeight M S
  let q := unboundedInterfaceSosEmbedding S I
  have hqReal : (quotientFiberExcess Q h q : ℝ) = 0 := by
    rw [unboundedInterfaceSosEmbedding_energy S I, hE]
  have hq : quotientFiberExcess Q h q = 0 := by
    exact_mod_cast hqReal
  let D := quotientFiberDefectSupportFinset Q h q
  have hDcard : D.card = 0 := by
    have hbound := quotientFiberExcess_ge_two_card Q h q
    dsimp [D]
    rw [hq] at hbound
    omega
  have hD : D = ∅ := Finset.card_eq_zero.mp hDcard
  have hsupport : PlaneDiffSupport q.1 h.1 = ∅ := by
    rw [quotientFiberDefectSupport_lift Q h q]
    change quotientSupportLift Q (D : Set _) = ∅
    rw [hD]
    ext x
    simp [quotientSupportLift]
  have hheight := interfaceFirstFiberReferenceHeight_eq M S
  have hsupport' : PlaneDiffSupport I.1.1 S.1 = ∅ := by
    simpa [q, h, unboundedInterfaceSosEmbedding, hheight] using hsupport
  funext c
  rcases c with ⟨x,y,z⟩
  have hcolumn : column I.1.1 (x,y) = column (sosSpin S.1) (x,y) := by
    have hnot : (x,y) ∉ PlaneDiffSupport I.1.1 S.1 := by
      rw [hsupport']
      simp
    simpa [PlaneDiffSupport] using hnot
  exact congrFun hcolumn z

/-- A physically rooted zero-excess interface is exactly its third-stage graph.
The SOS part of its excess vanishes, and the unbounded first fiber has only
the graph state at zero excess. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceGroundState_isThirdStageGraph
    {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (hE : physicalInterfaceExcessEnergy I.1 = 0) :
    I.1.1 = sosSpin (physicalInterfaceRootThirdStageSos I).1 := by
  let S := physicalInterfaceRootThirdStageSos I
  let F : PhysicalInterfaceThirdStageFiber S := ⟨I, rfl⟩
  let J := physicalInterfaceThirdStageFiberEquiv S F
  have hdrop := (physicalInterfaceExcessEnergy_zero_iff I).mp hE |>.1
  have hJspin : J.1.1 = I.1.1 := by
    simp [J, F, physicalInterfaceThirdStageFiberEquiv]
  have hgraphJ : tetris 2 J.1.1 = sosSpin S.1 := by
    simpa [J, F, S, physicalInterfaceThirdStageFiberEquiv,
      physicalSosRootCylinder] using J.2
  have hgraph : tetris 2 I.1.1 = sosSpin S.1 := by
    rw [← hJspin]
    exact hgraphJ
  have hEnergyReal : (TiltedIsing.isingEnergy n I.1.1 : ℝ) =
      (TiltedIsing.isingEnergy n (tetris 2 I.1.1) : ℝ) := by
    exact_mod_cast hdrop
  have hfirst : (TiltedIsing.isingEnergy n I.1.1 : ℝ) -
      (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) = 0 := by
    calc
      _ = (TiltedIsing.isingEnergy n (tetris 2 I.1.1) : ℝ) -
          (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) := by rw [hEnergyReal]
      _ = 0 := by rw [hgraph]; ring
  have hfixed := unboundedInterfaceSosFiber_zeroEnergy_eq_reference
    (physicalSosRootCylinder S) J hfirst
  calc
    I.1.1 = J.1.1 := hJspin.symm
    _ = sosSpin S.1 := hfixed

/-- Exact characterization of the zero-excess rooted carrier: its third-stage
height is monotone and the physical interface is that stage's graph. This
identifies the zero fiber before its cardinality is compared with the matching
carrier. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceGroundState_zeroStratumCharacterization
    {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    physicalInterfaceExcessEnergy I.1 = 0 ↔
      (physicalSosMonotone (physicalInterfaceRootThirdStageSos I).1 ∧
        I.1.1 = sosSpin (physicalInterfaceRootThirdStageSos I).1) := by
  constructor
  · intro hE
    exact ⟨physicalInterfaceGroundState_thirdStage_monotone I hE,
      physicalInterfaceGroundState_isThirdStageGraph I hE⟩
  · rintro ⟨hmono, hgraph⟩
    apply (physicalInterfaceExcessEnergy_zero_iff I).2
    constructor
    · have hthird : tetris 2 I.1.1 =
          sosSpin (physicalInterfaceRootThirdStageSos I).1 :=
        (physicalInterfaceThirdStageFiberEquiv
          (physicalInterfaceRootThirdStageSos I) ⟨I, rfl⟩).2
      have hfixed : tetris 2
          (sosSpin (physicalInterfaceRootThirdStageSos I).1) =
          sosSpin (physicalInterfaceRootThirdStageSos I).1 := by
        calc
          _ = tetris 2 I.1.1 := congrArg (tetris 2) hgraph.symm
          _ = _ := hthird
      rw [hgraph, hfixed]
    · obtain ⟨_, _, _, hzero⟩ := eq_physical_sos_excess n Θ₁ Θ₂
        (physicalInterfaceRootThirdStageSos I).1
        (physicalInterfaceRootThirdStageSos I).2.2
      exact hzero.mpr hmono

/-- The physical rooted ground-state carrier counted by `G_Γ` in the source.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
abbrev PhysicalInterfaceGroundStates (n Θ₁ Θ₂ : ℕ+) :=
  {I : PhysicalInterfaceRoot n Θ₁ Θ₂ //
    physicalInterfaceExcessEnergy I.1 = 0}

private theorem physicalInterface_graph_vertically_antitone (h : Square → ℤ) :
    AntitoneIn 2 (sosSpin h) := by
  intro c
  rcases c with ⟨x, y, z⟩
  change decide (z + 1 < h (x,y)) ≤ decide (z < h (x,y))
  by_cases hz : z + 1 < h (x,y)
  · simp [hz, show z < h (x,y) by omega]
  · simp [hz]

theorem physicalInterface_graph_tetris_fixed {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) :
    tetris 2 (sosSpin S.1) = sosSpin S.1 := by
  let M := Classical.choose (SosSorting.physicalSosSlab n Θ₁ Θ₂ S.1
    (by change S.1 ∈ fGamma n Θ₁ Θ₂; exact S.2.2))
  have hcfg := Classical.choose_spec (SosSorting.physicalSosSlab n Θ₁ Θ₂ S.1
    (by change S.1 ∈ fGamma n Θ₁ Θ₂; exact S.2.2))
  have hcfgSpin : sosSpin S.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    have hspin : occupiedCubeConfiguration S.1 = sosSpin S.1 := rfl
    change sosSpin S.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂
      (Classical.choose (SosSorting.physicalSosSlab n Θ₁ Θ₂ S.1
        (by change S.1 ∈ fGamma n Θ₁ Θ₂; exact S.2.2)))
    rw [← hspin]
    exact hcfg
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M
    (sosSpin S.1) hcfgSpin 2
  exact tetris_eq_self_of_antitone 2 (sosSpin S.1) hends
    (physicalInterface_graph_vertically_antitone S.1)

theorem physicalInterface_graph_columnHeight {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) :
    TiltedIsing.columnHeight (sosSpin S.1) = S.1 := by
  funext x
  rw [← charge_column_eq_columnHeight]
  exact charge_graphColumn (S.1 x)

/-- The monotone graph is an actual unbounded bubble-free interface, rooted
when its SOS height is rooted. The graph has a finite slab witness selected
from the SOS cylinder. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
noncomputable def physicalInterfaceGraphRoot {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) : PhysicalInterfaceRoot n Θ₁ Θ₂ := by
  let M := Classical.choose (SosSorting.physicalSosSlab n Θ₁ Θ₂ S.1
    (by change S.1 ∈ fGamma n Θ₁ Θ₂; exact S.2.2))
  have hcfg := Classical.choose_spec (SosSorting.physicalSosSlab n Θ₁ Θ₂ S.1
    (by change S.1 ∈ fGamma n Θ₁ Θ₂; exact S.2.2))
  let hgraph := (physicalSosRootCylinder S).2.2
  have hbubble := physicalInterface_graph_bubbleFree
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) M S.1 hgraph
  have hcfgSpin : sosSpin S.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    have hspin : occupiedCubeConfiguration S.1 = sosSpin S.1 := rfl
    change sosSpin S.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂
      (Classical.choose (SosSorting.physicalSosSlab n Θ₁ Θ₂ S.1
        (by change S.1 ∈ fGamma n Θ₁ Θ₂; exact S.2.2)))
    rw [← hspin]
    exact hcfg
  let I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ :=
    ⟨sosSpin S.1, ⟨M, hcfgSpin, hbubble⟩⟩
  refine ⟨I, ?_⟩
  have hroot := physicalInterfaceRootHeight_eq_thirdStage I
  rw [physicalInterface_graph_tetris_fixed S,
    physicalInterface_graph_columnHeight S] at hroot
  exact hroot.trans S.2.1

@[simp] theorem physicalInterfaceGraphRoot_spin
    {n Θ₁ Θ₂ : ℕ+} (S : PhysicalSosRoot n Θ₁ Θ₂) :
    (physicalInterfaceGraphRoot S).1.1 = sosSpin S.1 := by
  simp [physicalInterfaceGraphRoot]

@[simp] theorem physicalInterfaceGraphRoot_thirdStageSos
    {n Θ₁ Θ₂ : ℕ+} (S : PhysicalSosRoot n Θ₁ Θ₂) :
    physicalInterfaceRootThirdStageSos (physicalInterfaceGraphRoot S) = S := by
  apply Subtype.ext
  change physicalInterfaceThirdStageHeight (physicalInterfaceGraphRoot S).1 = S.1
  unfold physicalInterfaceThirdStageHeight
  rw [physicalInterfaceGraphRoot_spin,
    physicalInterface_graph_tetris_fixed S,
    physicalInterface_graph_columnHeight S]

/-- The monotone rooted SOS height selected by a physical zero-excess root. -/
def physicalInterfaceGroundStateMonotoneHeight {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceGroundStates n Θ₁ Θ₂) :
    {S : PhysicalSosRoot n Θ₁ Θ₂ // physicalSosMonotone S.1} :=
  ⟨physicalInterfaceRootThirdStageSos I.1,
    physicalInterfaceGroundState_thirdStage_monotone I.1 I.2⟩

/-- The graph interface associated to a rooted monotone physical SOS height. -/
noncomputable def physicalInterfaceGroundStateGraph {n Θ₁ Θ₂ : ℕ+}
    (S : {S : PhysicalSosRoot n Θ₁ Θ₂ // physicalSosMonotone S.1}) :
    PhysicalInterfaceGroundStates n Θ₁ Θ₂ := by
  let I := physicalInterfaceGraphRoot S.1
  have hthird : physicalInterfaceRootThirdStageSos I = S.1 :=
    physicalInterfaceGraphRoot_thirdStageSos S.1
  refine ⟨I, ?_⟩
  apply (physicalInterfaceGroundState_zeroStratumCharacterization I).2
  rw [hthird]
  exact ⟨S.2, physicalInterfaceGraphRoot_spin S.1⟩

/-- Rooted physical zero-excess interfaces are in bijection with rooted
monotone physical SOS heights. This restricts the common-root correspondence
to its zero-energy stratum. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceGroundStateToMonotoneEquiv {n Θ₁ Θ₂ : ℕ+} :
    PhysicalInterfaceGroundStates n Θ₁ Θ₂ ≃
      {S : PhysicalSosRoot n Θ₁ Θ₂ // physicalSosMonotone S.1} where
  toFun := physicalInterfaceGroundStateMonotoneHeight
  invFun := physicalInterfaceGroundStateGraph
  left_inv I := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change sosSpin (physicalInterfaceRootThirdStageSos I.1).1 = I.1.1.1
    exact (physicalInterfaceGroundState_isThirdStageGraph I.1 I.2).symm
  right_inv S := by
    apply Subtype.ext
    exact physicalInterfaceGraphRoot_thirdStageSos S.1

/-- The physical excess is unchanged by vertical translation, so the vertical
orbit action restricts to every excess stratum. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceExcessEnergy_vertical {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (k : ℤ) :
    physicalInterfaceExcessEnergy (physicalInterfaceVerticalAction k I) =
      physicalInterfaceExcessEnergy I := by
  unfold physicalInterfaceExcessEnergy
  rw [physicalInterfaceVerticalAction_val, physicalInterface_area_vertical]

/-- Restrict the physical vertical orbit equivalence to the zero-excess
stratum. This is the restriction needed before counting ground states by
common strips. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceZeroExcessVerticalEquiv {n Θ₁ Θ₂ : ℕ+} (k : ℤ) :
    {I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ //
      physicalInterfaceExcessEnergy I = 0} ≃
    {I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ //
      physicalInterfaceExcessEnergy I = 0} where
  toFun I := ⟨physicalInterfaceVerticalAction k I.1, by
    rw [physicalInterfaceExcessEnergy_vertical]
    exact I.2⟩
  invFun I := ⟨physicalInterfaceVerticalAction (-k) I.1, by
    rw [physicalInterfaceExcessEnergy_vertical]
    exact I.2⟩
  left_inv I := by
    apply Subtype.ext
    change physicalInterfaceVerticalAction (-k)
      (physicalInterfaceVerticalAction k I.1) = I.1
    rw [physicalInterfaceVerticalAction_comp, neg_add_cancel,
      physicalInterfaceVerticalAction_zero]
  right_inv I := by
    apply Subtype.ext
    change physicalInterfaceVerticalAction k
      (physicalInterfaceVerticalAction (-k) I.1) = I.1
    rw [physicalInterfaceVerticalAction_comp, add_neg_cancel,
      physicalInterfaceVerticalAction_zero]

/-- A common-volume interface window restricted to zero excess. -/
abbrev PhysicalInterfaceZeroExcessWindow (n Θ₁ Θ₂ : ℕ+) (L : ℤ) :=
  {I : PhysicalInterfaceVolumeWindow n Θ₁ Θ₂ L //
    physicalInterfaceExcessEnergy I.1 = 0}

/-- The physical common-volume strip equivalence restricts to the zero-excess
stratum because its strip translation preserves the physical interface area.
This is the zero-excess restriction required by the ground-state count
argument. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterface_zeroExcessCommonVolumeWindowEquiv
    (n Θ₁ Θ₂ : ℕ+) (m : ℕ) :
    PhysicalInterfaceZeroExcessWindow n Θ₁ Θ₂
        (((n : ℕ) : ℤ)^2 * (m : ℤ)) ≃
      (PhysicalInterfaceZeroExcessWindow n Θ₁ Θ₂ (((n : ℕ) : ℤ)^2) × Fin m) := by
  let e := physicalInterface_commonVolumeWindowEquiv n Θ₁ Θ₂ m
  let p : PhysicalInterfaceVolumeWindow n Θ₁ Θ₂ (((n : ℕ) : ℤ)^2) → Prop :=
    fun x => physicalInterfaceExcessEnergy x.1 = 0
  let q : PhysicalInterfaceVolumeWindow n Θ₁ Θ₂ (((n : ℕ) : ℤ)^2) × Fin m → Prop :=
    fun x => physicalInterfaceExcessEnergy x.1.1 = 0
  have hE (x : PhysicalInterfaceVolumeWindow n Θ₁ Θ₂
      (((n : ℕ) : ℤ)^2 * (m : ℤ))) :
      physicalInterfaceExcessEnergy (e x).1.1 =
        physicalInterfaceExcessEnergy x.1 := by
    change physicalInterfaceExcessEnergy
        (physicalInterfaceVerticalAction
          (-(physicalInterfaceThirdStageVolume n x.1 /
            (((n : ℕ) : ℤ)^2))) x.1) =
      physicalInterfaceExcessEnergy x.1
    exact physicalInterfaceExcessEnergy_vertical x.1 _
  have hsub (x : PhysicalInterfaceVolumeWindow n Θ₁ Θ₂
      (((n : ℕ) : ℤ)^2 * (m : ℤ))) :
      (physicalInterfaceExcessEnergy x.1 = 0) ↔ q (e x) := by
    change (physicalInterfaceExcessEnergy x.1 = 0) ↔
      physicalInterfaceExcessEnergy (e x).1.1 = 0
    rw [hE]
  exact (e.subtypeEquiv hsub).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := p))

/-! **Statements — zero-excess orbit helpers**
(the proof of Proposition 6.19 [`prop:physical-interface-law`]).

`physicalInterfaceExcessEnergy`:

```lean
def physicalInterfaceExcessEnergy {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : ℝ :=
  (TiltedIsing.isingEnergy n I.1 : ℝ) - (torusArea n Θ₁ Θ₂ : ℝ)
```

* Fixed torus and slopes: implicit `n Θ₁ Θ₂`.
* Actual unbounded physical interface: `I`.
* Excess `E(I)=A(I)-N₀`: the defining subtraction; `isingEnergy` is `A(I)`
  and `torusArea` is `N₀`.

`physicalInterfaceExcessEnergy_vertical`:

```lean
theorem physicalInterfaceExcessEnergy_vertical {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (k : ℤ) :
    physicalInterfaceExcessEnergy (physicalInterfaceVerticalAction k I) =
      physicalInterfaceExcessEnergy I
```

* Interface and physical vertical shift: `I k`.
* Preserved zero-excess predicate: equality of the two excesses in the
  conclusion.

`physicalInterfaceExcessEnergy_split`:

```lean
theorem physicalInterfaceExcessEnergy_split {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    physicalInterfaceExcessEnergy I.1 =
      ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n (tetris 2 I.1.1) : ℝ)) +
        (physicalHmsosExcessEnergy n Θ₁ Θ₂
          (physicalInterfaceRootThirdStageSos I).1 : ℝ)
```

* Fixed torus and slopes: implicit `n Θ₁ Θ₂`.
* Actual physically rooted interface: `I`.
* Energy drop from the interface to its third-stage graph: the first real
  difference in the sum.
* SOS excess of the third-stage height: the second summand, with the graph
  energy and reference torus area identified by `physicalGraph_isingEnergy`.

`physicalInterfaceExcessEnergy_zero_iff`:

```lean
theorem physicalInterfaceExcessEnergy_zero_iff {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    physicalInterfaceExcessEnergy I.1 = 0 ↔
      (TiltedIsing.isingEnergy n I.1.1 =
          TiltedIsing.isingEnergy n (tetris 2 I.1.1) ∧
        physicalHmsosExcessEnergy n Θ₁ Θ₂
          (physicalInterfaceRootThirdStageSos I).1 = 0)
```

* Fixed physical torus and slopes: implicit `n Θ₁ Θ₂`.
* Physically rooted bubble-free interface: `I`.
* The source zero-excess condition is the left side.
* Vanishing third-stage sorting area drop and vanishing SOS excess are the two
  right-side conjuncts. The proof uses the sorting energy inequality and the
  nonnegative SOS excess formula.

`PhysicalInterfaceGroundStates`:

```lean
abbrev PhysicalInterfaceGroundStates (n Θ₁ Θ₂ : ℕ+) :=
  {I : PhysicalInterfaceRoot n Θ₁ Θ₂ //
    physicalInterfaceExcessEnergy I.1 = 0}
```

* Fixed physical torus and slopes: `n Θ₁ Θ₂`.
* Physically rooted interface: `I : PhysicalInterfaceRoot ...`.
* Zero-excess condition: the subtype predicate; this is the carrier counted
  by `G_Γ` in the proof of Proposition 6.19 [`prop:physical-interface-law`].

`physicalInterfaceZeroExcessVerticalEquiv`:

```lean
def physicalInterfaceZeroExcessVerticalEquiv {n Θ₁ Θ₂ : ℕ+} (k : ℤ) :
    {I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ //
      physicalInterfaceExcessEnergy I = 0} ≃
    {I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ //
      physicalInterfaceExcessEnergy I = 0}
```

* Fixed torus and slopes: implicit `n Θ₁ Θ₂`.
* Zero-excess stratum: the subtype on both sides.
* Physical vertical orbit shift: `k`, acting by translation in `toFun` and
  by `-k` in `invFun`.
* Restriction of the orbit equivalence: the displayed equivalence.

`physicalInterface_zeroExcessCommonVolumeWindowEquiv`:

```lean
def physicalInterface_zeroExcessCommonVolumeWindowEquiv
    (n Θ₁ Θ₂ : ℕ+) (m : ℕ) :
    PhysicalInterfaceZeroExcessWindow n Θ₁ Θ₂
        (((n : ℕ) : ℤ)^2 * (m : ℤ)) ≃
      (PhysicalInterfaceZeroExcessWindow n Θ₁ Θ₂ (((n : ℕ) : ℤ)^2) × Fin m)
```

* Physical torus and positive slopes: `n Θ₁ Θ₂`.
* Wide zero-excess volume strip: the domain, of width `n² m`.
* Fundamental zero-excess volume strip: the first codomain coordinate, of width `n²`.
* Exact strip multiplicity: the second codomain coordinate `Fin m`.
* The restriction is preserved by the vertical action used in the common-volume
  window equivalence, using `physicalInterfaceExcessEnergy_vertical`.

This restricts the vertical orbit action to the zero-excess stratum; it does
not by itself count the stratum against `𝓜_Γ`.
-/

/-! **Statements — zero-stratum declarations**
(the proof of Proposition 6.19 [`prop:physical-interface-law`]).

Verbatim Lean statements:

```lean
theorem physicalInterfaceGroundState_thirdStage_monotone
    {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (hE : physicalInterfaceExcessEnergy I.1 = 0) :
    physicalSosMonotone (physicalInterfaceRootThirdStageSos I).1

theorem unboundedInterfaceSosFiber_zeroEnergy_eq_reference
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} (S : SosCylinderHeight n Θ₁ Θ₂ M)
    (I : UnboundedInterfaceSosFiber S)
    (hE : (TiltedIsing.isingEnergy n I.1.1 : ℝ) -
      (TiltedIsing.isingEnergy n (sosSpin S.1) : ℝ) = 0) :
    I.1.1 = sosSpin S.1

theorem physicalInterfaceGroundState_isThirdStageGraph
    {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (hE : physicalInterfaceExcessEnergy I.1 = 0) :
    I.1.1 = sosSpin (physicalInterfaceRootThirdStageSos I).1

theorem physicalInterfaceGroundState_zeroStratumCharacterization
    {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    physicalInterfaceExcessEnergy I.1 = 0 ↔
      (physicalSosMonotone (physicalInterfaceRootThirdStageSos I).1 ∧
        I.1.1 = sosSpin (physicalInterfaceRootThirdStageSos I).1)
```

* Fixed torus and slopes: the implicit `n Θ₁ Θ₂` binders.
* Rooted physical interface and its excess-zero hypothesis: `I` and `hE` in
  `physicalInterfaceGroundState_thirdStage_monotone` and
  `physicalInterfaceGroundState_isThirdStageGraph`.
* Monotone third-stage height: the conclusion of the first theorem and first
  conjunct of `physicalInterfaceGroundState_zeroStratumCharacterization`.
* Equality to the third-stage graph: the conclusion of the graph theorem and
  second conjunct of the characterization.
* Exact unrestricted SOS first fiber and its zero-energy hypothesis: `S`,
  `I : UnboundedInterfaceSosFiber S`, and `hE` in
  `unboundedInterfaceSosFiber_zeroEnergy_eq_reference`; the conclusion fixes
  that fiber state to its graph reference.
* The characterization theorem has no added hypotheses: both source clauses
  are exactly its two equivalence directions.

Statement — `physicalInterfaceGroundStateToMonotoneEquiv`:

```lean
def physicalInterfaceGroundStateToMonotoneEquiv {n Θ₁ Θ₂ : ℕ+} :
    PhysicalInterfaceGroundStates n Θ₁ Θ₂ ≃
      {S : PhysicalSosRoot n Θ₁ Θ₂ // physicalSosMonotone S.1}
```

* Fixed torus and slopes: implicit `n Θ₁ Θ₂`.
* Rooted zero-excess interface carrier: equivalence domain.
* Rooted monotone SOS height carrier: equivalence codomain.
* Forward map: third-stage height with monotonicity supplied by the
  zero-excess characterization.
* Inverse map: graph interface constructed from the rooted monotone height.
* Inverse laws: zero-excess graph rigidity and recovery of the original
  third-stage SOS height.

-/

end
end TiltedIsing.Impl.Transfer

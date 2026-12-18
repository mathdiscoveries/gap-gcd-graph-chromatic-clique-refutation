module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import GapGcdGraph.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Disproof of `GapGcdGraph.gapGcdGraph_chromatic_le_clique_succ`

We prove the exact negation of the conjecture at counterexample `(n = 14850, k = 6)`:
1. `(gapGcdGraph 14850).CliqueFree 7`: verified in pure kernel via the reciprocal quotient
   reduction `m_i = v / (v - u_i)` (`2 ≤ m_1 < … < m_6`, `lcm ≤ 14850`, `m_1 ≤ 2475`,
   `(m_j - m_i) ∣ m_i * (m_i - 1)`), checked across `m_1 ∈ {2, …, 2475}` in 5 chunks.
2. `¬ Nonempty ((gapGcdGraph 14850).Coloring (Fin 7))`: verified in pure kernel via a
   66-vertex 11-smooth induced subgraph `H ⊆ D_14850` (`min = 9240`, `max = 14850`) and a
   6,470-op bitmask DSATUR refutation tape (`515` branches, `0 sorry`, `0 native_decide`).
-/

namespace GapGcdGraph

namespace DisproofCore

/- ## Part 1: Pure-Kernel `CliqueFree 7` for `D_14850` via Reciprocal Quotient Reduction -/

private def addAllDivs (n k : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | f + 1, acc =>
      if k * k > n then acc
      else if n % k == 0 then
        let q := n / k
        let acc1 := k :: acc
        let acc2 := if q != k then q :: acc1 else acc1
        addAllDivs n (k + 1) f acc2
      else
        addAllDivs n (k + 1) f acc

private def allDivs (n : Nat) : List Nat :=
  addAllDivs n 1 50 []

private def collectInner (m1 g : Nat) : List Nat → List Nat → List Nat
  | [], a => a
  | diff :: ds, a =>
      let m2 := m1 + g * diff
      if m2 ≤ 14850 && Nat.lcm m1 m2 ≤ 14850 then
        collectInner m1 g ds (m2 :: a)
      else
        collectInner m1 g ds a

private def collectPairs (m1 : Nat) (d2s : List Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | g :: gs, acc => collectPairs m1 d2s gs (collectInner m1 g d2s acc)

private def upCands (m1 : Nat) : List Nat :=
  collectPairs m1 (allDivs (m1 - 1)) (allDivs m1) []

private def mAdj (a b : Nat) : Bool :=
  if a < b then (a * (a - 1)) % (b - a) == 0
  else if b < a then (b * (b - 1)) % (a - b) == 0
  else false

private def hasLcmCliqueAux (L k : Nat) (sub : Nat → List Nat → Bool) : List Nat → Bool
  | [] => false
  | a :: rest =>
      let L2 := Nat.lcm L a
      (if L2 ≤ 14850 then
        let f := rest.filter (fun b => mAdj a b && decide (Nat.lcm L2 b ≤ 14850))
        if f.length < k then false else sub L2 f
      else false) || hasLcmCliqueAux L k sub rest

private def hasLcmClique : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | k + 1, L, ds =>
      if ds.length < k + 1 then false
      else hasLcmCliqueAux L k (hasLcmClique k) ds

private def checkM1 (m1 : Nat) : Bool :=
  !hasLcmClique 5 m1 (upCands m1)

private def checkMRange (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => checkM1 lo && checkMRange (lo + 1) n

private theorem nodup_length_le_of_subset {α : Type*} [DecidableEq α] {C L : List α}
    (hnd : C.Nodup) (hsub : ∀ x ∈ C, x ∈ L) : C.length ≤ L.length := by
  calc C.length = C.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  _ ≤ L.toFinset.card :=
      Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
  _ ≤ L.length := List.toFinset_card_le L

private theorem mem_addAllDivs_acc (n k f : Nat) (acc : List Nat) (x : Nat) (hx : x ∈ acc) :
    x ∈ addAllDivs n k f acc := by
  induction f generalizing k acc with
  | zero => exact hx
  | succ f ih =>
      unfold addAllDivs
      split
      · exact hx
      · split
        · apply ih
          split
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
          · exact List.mem_cons_of_mem _ hx
        · exact ih (k + 1) acc hx

private theorem mem_addAllDivs_of_le (n k f : Nat) (acc : List Nat) (m d : Nat)
    (hm_ge : k ≤ m) (hm_lt : m < k + f) (hm_sq : m * m ≤ n)
    (hm_dvd : m ∣ n) (hd_eq : d = m ∨ d = n / m) :
    d ∈ addAllDivs n k f acc := by
  induction f generalizing k acc with
  | zero => omega
  | succ f ih =>
      unfold addAllDivs
      have hnot_gt : ¬ (k * k > n) := by
        have : k * k ≤ m * m := Nat.mul_le_mul hm_ge hm_ge
        omega
      rw [ite_eq_right hnot_gt]
      by_cases hkm : k = m
      · subst hkm
        have hmod : (n % k == 0) = true := by
          rw [beq_iff_eq]
          exact Nat.mod_eq_zero_of_dvd hm_dvd
        rw [ite_eq_left hmod]
        apply mem_addAllDivs_acc
        rcases hd_eq with rfl | rfl
        · split
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · exact List.mem_cons_self ..
        · by_cases hqk : n / k = k
          · rw [hqk]
            split
            · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            · exact List.mem_cons_self ..
          · have hne : (n / k != k) = true := by simp [hqk]
            rw [ite_eq_left hne]
            exact List.mem_cons_self ..
      · split
        · exact ih (k + 1) _ (by omega) (by omega)
        · exact ih (k + 1) _ (by omega) (by omega)

private theorem mem_allDivs (n d : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 2475) (hd1 : 1 ≤ d) (hdvd : d ∣ n) :
    d ∈ allDivs n := by
  unfold allDivs
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  by_cases hdq : d ≤ n / d
  · have hsq : d * d ≤ n := by
      calc d * d ≤ d * (n / d) := Nat.mul_le_mul_left d hdq
      _ = n := hmul
    have hd50 : d < 1 + 50 := by
      by_contra h
      have : 51 * 51 ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact mem_addAllDivs_of_le n 1 50 [] d d hd1 hd50 hsq hdvd (Or.inl rfl)
  · have hqd : n / d ≤ d := by omega
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hsq : (n / d) * (n / d) ≤ n := by
      calc (n / d) * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right (n / d) hqd
      _ = n := hmul
    have hq50 : n / d < 1 + 50 := by
      by_contra h
      have : 51 * 51 ≤ (n / d) * (n / d) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hqdvd : (n / d) ∣ n := ⟨d, by rw [Nat.mul_comm]; exact hmul.symm⟩
    have hnq : d = n / (n / d) := by
      calc d = d * (n / d) / (n / d) := (Nat.mul_div_cancel d hq_pos).symm
      _ = n / (n / d) := by rw [hmul]
    exact mem_addAllDivs_of_le n 1 50 [] (n / d) d hq_pos hq50 hsq hqdvd (Or.inr hnq)

private theorem mem_collectInner_acc (m1 g : Nat) (ds a : List Nat) (x : Nat) (hx : x ∈ a) :
    x ∈ collectInner m1 g ds a := by
  induction ds generalizing a with
  | nil => exact hx
  | cons d rest ih =>
      unfold collectInner
      dsimp only
      split
      · exact ih _ (List.mem_cons_of_mem _ hx)
      · exact ih _ hx

private theorem mem_collectInner_of_mem (m1 g : Nat) (ds a : List Nat) (diff : Nat)
    (hdiff : diff ∈ ds) (hle : m1 + g * diff ≤ 14850) (hlcm : Nat.lcm m1 (m1 + g * diff) ≤ 14850) :
    m1 + g * diff ∈ collectInner m1 g ds a := by
  induction ds generalizing a with
  | nil => cases hdiff
  | cons d rest ih =>
      unfold collectInner
      dsimp only
      rcases List.mem_cons.mp hdiff with rfl | hmem
      · have hcond : (decide (m1 + g * diff ≤ 14850) && decide (Nat.lcm m1 (m1 + g * diff) ≤ 14850)) = true := by
          simp [hle, hlcm]
        rw [ite_eq_left hcond]
        exact mem_collectInner_acc m1 g rest _ _ (List.mem_cons_self ..)
      · split
        · exact ih _ hmem
        · exact ih _ hmem

private theorem mem_collectPairs_acc (m1 : Nat) (d2s gs acc : List Nat) (x : Nat) (hx : x ∈ acc) :
    x ∈ collectPairs m1 d2s gs acc := by
  induction gs generalizing acc with
  | nil => exact hx
  | cons g rest ih =>
      unfold collectPairs
      exact ih _ (mem_collectInner_acc m1 g d2s acc x hx)

private theorem mem_collectPairs_of_mem (m1 : Nat) (d2s gs acc : List Nat) (g diff : Nat)
    (hg : g ∈ gs) (hdiff : diff ∈ d2s)
    (hle : m1 + g * diff ≤ 14850) (hlcm : Nat.lcm m1 (m1 + g * diff) ≤ 14850) :
    m1 + g * diff ∈ collectPairs m1 d2s gs acc := by
  induction gs generalizing acc with
  | nil => cases hg
  | cons g' rest ih =>
      unfold collectPairs
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact mem_collectPairs_acc m1 d2s rest _ _
          (mem_collectInner_of_mem m1 g d2s acc diff hdiff hle hlcm)
      · exact ih _ hmem

private theorem mem_upCands (m1 m2 : Nat) (hm1_ge : 2 ≤ m1) (hm1_le : m1 ≤ 2475)
    (hlt : m1 < m2) (hm2_le : m2 ≤ 14850) (hlcm : Nat.lcm m1 m2 ≤ 14850)
    (hdvd : (m2 - m1) ∣ m1 * (m1 - 1)) :
    m2 ∈ upCands m1 := by
  let g := Nat.gcd m1 m2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m2 (by omega)
  have hg_dvd1 : g ∣ m1 := Nat.gcd_dvd_left m1 m2
  have hg_dvd2 : g ∣ m2 := Nat.gcd_dvd_right m1 m2
  let x := m1 / g
  let y := m2 / g
  have hgx : g * x = m1 := Nat.mul_div_cancel' hg_dvd1
  have hgy : g * y = m2 := Nat.mul_div_cancel' hg_dvd2
  have hxy : x < y := by
    by_contra h
    have : g * y ≤ g * x := Nat.mul_le_mul_left g (by omega)
    omega
  have hcop : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hg_pos
  let diff := y - x
  have hdiff_pos : 1 ≤ diff := by omega
  have hm2_eq : m2 = m1 + g * diff := by
    have : g * x + g * diff = g * y := by rw [← Nat.mul_add]; congr 1; omega
    omega
  have hsub_eq : m2 - m1 = g * diff := by omega
  have hdiff_dvd_mul : diff ∣ x * (m1 - 1) := by
    have hdvd' : g * diff ∣ g * (x * (m1 - 1)) := by
      rw [← hsub_eq, ← Nat.mul_assoc, hgx]
      exact hdvd
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd'
  have hcop_dx : Nat.Coprime diff x := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hy_eq : y = x + diff := by omega
    have h1 : Nat.gcd diff x ∣ x := Nat.gcd_dvd_right diff x
    have h2 : Nat.gcd diff x ∣ diff := Nat.gcd_dvd_left diff x
    have h3 : Nat.gcd diff x ∣ y := by rw [hy_eq]; exact Nat.dvd_add h1 h2
    have h4 : Nat.gcd diff x ∣ Nat.gcd x y := Nat.dvd_gcd h1 h3
    rw [hcop.gcd_eq_one] at h4
    exact Nat.eq_one_of_dvd_one h4
  have hdiff_dvd : diff ∣ (m1 - 1) := hcop_dx.dvd_of_dvd_mul_left hdiff_dvd_mul
  have hg_mem : g ∈ allDivs m1 := mem_allDivs m1 g (by omega) hm1_le hg_pos hg_dvd1
  have hdiff_mem : diff ∈ allDivs (m1 - 1) := mem_allDivs (m1 - 1) diff (by omega) (by omega) hdiff_pos hdiff_dvd
  unfold upCands
  rw [hm2_eq] at hm2_le hlcm ⊢
  exact mem_collectPairs_of_mem m1 (allDivs (m1 - 1)) (allDivs m1) [] g diff hg_mem hdiff_mem hm2_le hlcm

private theorem hasLcmClique_of_subset (v : Nat) (hv1 : 1 ≤ v) (hv2 : v ≤ 14850) :
    ∀ (k L : Nat) (ds C : List Nat),
      L ∣ v → C.Nodup → C.length = k → (∀ x ∈ C, x ∈ ds) →
      (∀ x ∈ C, x ∣ v) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → mAdj x y = true) →
      hasLcmClique k L ds = true
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, L, ds, C, hLv, hnd, hlen, hsub, hdvdv, hadj => by
      have hlen_le : k + 1 ≤ ds.length := by
        rw [← hlen]
        exact nodup_length_le_of_subset hnd hsub
      unfold hasLcmClique
      rw [ite_eq_right (by omega : ¬ ds.length < k + 1)]
      induction ds generalizing C with
      | nil => simp at hlen_le
      | cons a rest ih =>
          unfold hasLcmCliqueAux
          dsimp only
          by_cases ha : a ∈ C
          · rw [Bool.or_eq_true]
            left
            have hL2v : Nat.lcm L a ∣ v := Nat.lcm_dvd hLv (hdvdv a ha)
            have hL2_le : Nat.lcm L a ≤ 14850 := le_trans (Nat.le_of_dvd hv1 hL2v) hv2
            rw [ite_eq_left hL2_le]
            let C' := C.erase a
            have hnd' : C'.Nodup := hnd.erase a
            have hlen' : C'.length = k := by
              rw [List.length_erase_of_mem ha, hlen]
              omega
            have hsub' : ∀ b ∈ C', b ∈ rest.filter (fun b => mAdj a b && decide (Nat.lcm (Nat.lcm L a) b ≤ 14850)) := by
              intro b hb
              rw [List.mem_filter]
              have hbC : b ∈ C := List.mem_of_mem_erase hb
              have hbne : b ≠ a := (List.Nodup.mem_erase_iff hnd).mp hb |>.1
              have hbrest : b ∈ rest := by
                rcases List.mem_cons.mp (hsub b hbC) with rfl | h
                · exact absurd rfl hbne
                · exact h
              have hL3v : Nat.lcm (Nat.lcm L a) b ∣ v := Nat.lcm_dvd hL2v (hdvdv b hbC)
              have hL3_le : Nat.lcm (Nat.lcm L a) b ≤ 14850 := le_trans (Nat.le_of_dvd hv1 hL3v) hv2
              refine ⟨hbrest, ?_⟩
              simp [hadj a ha b hbC hbne.symm, hL3_le]
            have hf_len : k ≤ (rest.filter (fun b => mAdj a b && decide (Nat.lcm (Nat.lcm L a) b ≤ 14850))).length := by
              rw [← hlen']
              exact nodup_length_le_of_subset hnd' hsub'
            rw [ite_eq_right (by omega : ¬ (rest.filter _).length < k)]
            have hdvdv' : ∀ x ∈ C', x ∣ v := fun x hx => hdvdv x (List.mem_of_mem_erase hx)
            have hadj' : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → mAdj x y = true := fun x hx y hy hne =>
              hadj x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy) hne
            exact hasLcmClique_of_subset v hv1 hv2 k (Nat.lcm L a) _ C' hL2v hnd' hlen' hsub' hdvdv' hadj'
          · rw [Bool.or_eq_true]
            right
            have hsub_rest : ∀ b ∈ C, b ∈ rest := by
              intro b hb
              rcases List.mem_cons.mp (hsub b hb) with rfl | h
              · exact absurd hb ha
              · exact h
            have hlen_rest : k + 1 ≤ rest.length := by
              rw [← hlen]
              exact nodup_length_le_of_subset hnd hsub_rest
            exact ih C hnd hlen hsub_rest hdvdv hadj hlen_rest

private theorem checkMRange_sound (lo n : Nat) (h : checkMRange lo n = true) :
    ∀ m, lo ≤ m → m < lo + n → checkM1 m = true := by
  induction n generalizing lo with
  | zero => intro m h1 h2; omega
  | succ n ih =>
      unfold checkMRange at h
      rw [Bool.and_eq_true] at h
      intro m h1 h2
      by_cases hmeq : m = lo
      · subst hmeq; exact h.1
      · exact ih (lo + 1) h.2 m (by omega) (by omega)

private theorem no7_m_chunk_0 : checkMRange 2 500 = true := by decide +kernel
private theorem no7_m_chunk_1 : checkMRange 502 500 = true := by decide +kernel
private theorem no7_m_chunk_2 : checkMRange 1002 500 = true := by decide +kernel
private theorem no7_m_chunk_3 : checkMRange 1502 500 = true := by decide +kernel
private theorem no7_m_chunk_4 : checkMRange 2002 474 = true := by decide +kernel

private theorem checkM1_all (m1 : Nat) (h1 : 2 ≤ m1) (h2 : m1 ≤ 2475) :
    checkM1 m1 = true := by
  if h0 : m1 ≤ 501 then
    exact checkMRange_sound 2 500 no7_m_chunk_0 m1 (by omega) (by omega)
  else   if h1 : m1 ≤ 1001 then
    exact checkMRange_sound 502 500 no7_m_chunk_1 m1 (by omega) (by omega)
  else   if h2 : m1 ≤ 1501 then
    exact checkMRange_sound 1002 500 no7_m_chunk_2 m1 (by omega) (by omega)
  else   if h3 : m1 ≤ 2001 then
    exact checkMRange_sound 1502 500 no7_m_chunk_3 m1 (by omega) (by omega)
  else   if h4 : m1 ≤ 2475 then
    exact checkMRange_sound 2002 474 no7_m_chunk_4 m1 (by omega) (by omega)
  else omega

private theorem adj_implies_dvd_both {n : Nat} {u v : PosVert n}
    (hadj : (gapGcdGraph n).Adj u v) (huv : u.1 < v.1) :
    (v.1 - u.1) ∣ u.1 ∧ (v.1 - u.1) ∣ v.1 := by
  have hgcd : Nat.gcd u.1 v.1 = Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) := hadj.2
  have habs : Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) = v.1 - u.1 := by omega
  rw [habs] at hgcd
  rw [← hgcd]
  exact ⟨Nat.gcd_dvd_left u.1 v.1, Nat.gcd_dvd_right u.1 v.1⟩

private theorem m_pair_dvd {v u1 u2 : Nat} (hv_pos : 0 < v)
    (hu1_lt : u1 < v) (hu2_lt : u2 < v) (hu12 : u1 < u2)
    (hd1 : (v - u1) ∣ v) (hd2 : (v - u2) ∣ v) (hdu : (u2 - u1) ∣ u1) :
    let m1 := v / (v - u1)
    let m2 := v / (v - u2)
    m1 < m2 ∧ (m2 - m1) ∣ m1 * (m1 - 1) := by
  dsimp only
  set d1 := v - u1
  set d2 := v - u2
  set m1 := v / d1
  set m2 := v / d2
  have hd1_pos : 0 < d1 := by omega
  have hd2_pos : 0 < d2 := by omega
  have hmul1 : d1 * m1 = v := Nat.mul_div_cancel' hd1
  have hmul2 : d2 * m2 = v := Nat.mul_div_cancel' hd2
  have hd21 : d2 < d1 := by omega
  have hm2_pos : 0 < m2 := Nat.div_pos (Nat.le_of_dvd hv_pos hd2) hd2_pos
  have hm1_ge1 : 1 ≤ m1 := Nat.div_pos (Nat.le_of_dvd hv_pos hd1) hd1_pos
  have hm12 : m1 < m2 := by
    by_contra h
    have h1 : d2 * m2 < d1 * m1 := by
      calc d2 * m2 < d1 * m2 := Nat.mul_lt_mul_of_pos_right hd21 hm2_pos
      _ ≤ d1 * m1 := Nat.mul_le_mul_left d1 (by omega)
    omega
  refine ⟨hm12, ?_⟩
  -- m1 * m2 * (u2 - u1) = v * (m2 - m1) and m1 * m2 * u1 = v * m2 * (m1 - 1)
  have hsub_u : u2 - u1 = d1 - d2 := by omega
  have heq_lhs : m1 * m2 * (u2 - u1) = v * (m2 - m1) := by
    have h1 : m1 * m2 * d1 = v * m2 := by
      calc m1 * m2 * d1 = (d1 * m1) * m2 := by ring
      _ = v * m2 := by rw [hmul1]
    have h2 : m1 * m2 * d2 = v * m1 := by
      calc m1 * m2 * d2 = (d2 * m2) * m1 := by ring
      _ = v * m1 := by rw [hmul2]
    rw [hsub_u, Nat.mul_sub_left_distrib, h1, h2, Nat.mul_sub_left_distrib]
  have heq_rhs : m1 * m2 * u1 = v * (m2 * (m1 - 1)) := by
    have hu1_eq : u1 = v - d1 := by omega
    have h1 : m1 * m2 * d1 = v * m2 := by
      calc m1 * m2 * d1 = (d1 * m1) * m2 := by ring
      _ = v * m2 := by rw [hmul1]
    rw [hu1_eq, Nat.mul_sub_left_distrib, h1]
    have h2 : m1 * m2 * v = v * (m2 * m1) := by ring
    rw [h2, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    ring_nf
  have hdvd_v : v * (m2 - m1) ∣ v * (m2 * (m1 - 1)) := by
    rw [← heq_lhs, ← heq_rhs]
    exact Nat.mul_dvd_mul_left (m1 * m2) hdu
  have hdvd_m2 : (m2 - m1) ∣ m2 * (m1 - 1) :=
    (Nat.mul_dvd_mul_iff_left hv_pos).mp hdvd_v
  have hdecomp : m2 * (m1 - 1) = (m2 - m1) * (m1 - 1) + m1 * (m1 - 1) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [hdecomp] at hdvd_m2
  exact (Nat.dvd_add_right (dvd_mul_right (m2 - m1) (m1 - 1))).mp hdvd_m2

private theorem cliqueFree7_14850 : (gapGcdGraph 14850).CliqueFree 7 := by
  intro s hs
  obtain ⟨hcl, hcard⟩ := hs
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  let vals : Finset Nat := s.image Subtype.val
  have hvals_ne : vals.Nonempty := hne.image Subtype.val
  let v := vals.max' hvals_ne
  have hv_mem : v ∈ vals := Finset.max'_mem vals hvals_ne
  obtain ⟨vmax, hvmax_s, hvmax_val⟩ := Finset.mem_image.mp hv_mem
  have hv1 : 1 ≤ v := by rw [← hvmax_val]; exact vmax.2.1
  have hv2 : v ≤ 14850 := by rw [← hvmax_val]; exact vmax.2.2
  let s' := s.erase vmax
  have hs'_card : s'.card = 6 := by
    rw [Finset.card_erase_of_mem hvmax_s, hcard]
  have hs'_props : ∀ u ∈ s', u.1 < v ∧ (v - u.1) ∣ v := by
    intro u hu
    have hu_s : u ∈ s := Finset.mem_of_mem_erase hu
    have hu_ne : u ≠ vmax := Finset.ne_of_mem_erase hu
    have hu_le : u.1 ≤ v := Finset.le_max' vals u.1 (Finset.mem_image_of_mem _ hu_s)
    have hu_lt : u.1 < v := by
      by_contra h
      have heq : u.1 = v := by omega
      exact hu_ne (Subtype.ext (heq.trans hvmax_val.symm))
    have hadj_uv : (gapGcdGraph 14850).Adj u vmax := hcl hu_s hvmax_s hu_ne
    have hdvd := (adj_implies_dvd_both hadj_uv (by omega)).2
    rw [hvmax_val] at hdvd
    exact ⟨hu_lt, hdvd⟩
  let mFun : PosVert 14850 → Nat := fun u => v / (v - u.1)
  have hm_mul : ∀ u ∈ s', (v - u.1) * mFun u = v := fun u hu =>
    Nat.mul_div_cancel' (hs'_props u hu).2
  have hm_inj : Set.InjOn mFun (s' : Set (PosVert 14850)) := by
    intro a ha b hb heq
    have ha_mul := hm_mul a ha
    have hb_mul := hm_mul b hb
    have hlt_a := (hs'_props a ha).1
    have hlt_b := (hs'_props b hb).1
    have hma_pos : 0 < mFun a := Nat.div_pos (Nat.le_of_dvd (by omega) (hs'_props a ha).2) (by omega)
    have hd_eq : v - a.1 = v - b.1 := by
      have : (v - a.1) * mFun a = (v - b.1) * mFun a := by rw [ha_mul, heq, hb_mul]
      exact Nat.eq_of_mul_eq_mul_right hma_pos this
    apply Subtype.ext
    omega
  let ms : Finset Nat := s'.image mFun
  have hms_card : ms.card = 6 := by
    rw [Finset.card_image_of_injOn hm_inj, hs'_card]
  have hms_ne : ms.Nonempty := Finset.card_pos.mp (by omega)
  let m1 := ms.min' hms_ne
  have hm1_mem : m1 ∈ ms := Finset.min'_mem ms hms_ne
  obtain ⟨u1, hu1_s', hu1_m⟩ := Finset.mem_image.mp hm1_mem
  have hm1_dvd : m1 ∣ v := ⟨v - u1.1, by rw [Nat.mul_comm, ← hu1_m]; exact (hm_mul u1 hu1_s').symm⟩
  have hm1_ge2 : 2 ≤ m1 := by
    have hmul := hm_mul u1 hu1_s'
    rw [hu1_m] at hmul
    have hu1_pos : 1 ≤ u1.1 := u1.2.1
    have hlt1 := (hs'_props u1 hu1_s').1
    by_contra h
    have hm1_le1 : m1 ≤ 1 := by omega
    have : (v - u1.1) * m1 ≤ (v - u1.1) * 1 := Nat.mul_le_mul_left (v - u1.1) hm1_le1
    omega
  -- Prove m1 <= 2475 because d1 = v - u1.1 >= 6 (since there are 6 distinct positive d's <= d1!)
  have hm1_le : m1 ≤ 2475 := by
    let ds : Finset Nat := s'.image (fun u => v - u.1)
    have hd_inj : Set.InjOn (fun u : PosVert 14850 => v - u.1) (s' : Set (PosVert 14850)) := by
      intro a ha b hb heq
      dsimp only at heq
      have ha_lt := (hs'_props a ha).1
      have hb_lt := (hs'_props b hb).1
      apply Subtype.ext; omega
    have hds_card : ds.card = 6 := by rw [Finset.card_image_of_injOn hd_inj, hs'_card]
    have hds_sub : ds ⊆ Finset.Icc 1 (v - u1.1) := by
      intro d hd
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
      have hlt_u := (hs'_props u hu).1
      have hm_le : m1 ≤ mFun u := Finset.min'_le ms (mFun u) (Finset.mem_image_of_mem mFun hu)
      have hmul_u := hm_mul u hu
      have hmul_1 := hm_mul u1 hu1_s'
      rw [hu1_m] at hmul_1
      have hd_le : v - u.1 ≤ v - u1.1 := by
        by_contra h
        have hgt : v - u1.1 < v - u.1 := by omega
        have hprod : (v - u1.1) * m1 < (v - u.1) * mFun u :=
          Nat.mul_lt_mul_of_lt_of_le' hgt hm_le (by omega)
        omega
      exact Finset.mem_Icc.mpr ⟨by omega, hd_le⟩
    have hcard_le : 6 ≤ v - u1.1 := by
      have h1 := Finset.card_le_card hds_sub
      rw [hds_card, Nat.card_Icc] at h1
      omega
    have hmul_1 := hm_mul u1 hu1_s'
    rw [hu1_m] at hmul_1
    have h6m : 6 * m1 ≤ v := by
      calc 6 * m1 ≤ (v - u1.1) * m1 := Nat.mul_le_mul_right m1 hcard_le
      _ = v := hmul_1
    omega
  -- Now C = (ms.erase m1).toList is a 5-clique in upCands m1 with all elements dividing v!
  let ms' := ms.erase m1
  have hms'_card : ms'.card = 5 := by rw [Finset.card_erase_of_mem hm1_mem, hms_card]
  let C : List Nat := ms'.toList
  have hnd : C.Nodup := ms'.nodup_toList
  have hlen : C.length = 5 := by rw [Finset.length_toList, hms'_card]
  have hpair_m : ∀ x ∈ ms, ∀ y ∈ ms, x < y → (y - x) ∣ x * (x - 1) := by
    intro x hx y hy hxy
    obtain ⟨ux, hux, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨uy, huy, rfl⟩ := Finset.mem_image.mp hy
    have hne_u : ux ≠ uy := fun h => by subst h; omega
    have hmul_x := hm_mul ux hux
    have hmul_y := hm_mul uy huy
    have hlt_ux := (hs'_props ux hux).1
    have hlt_uy := (hs'_props uy huy).1
    have hux_lt_uy : ux.1 < uy.1 := by
      by_contra h
      have hge : uy.1 ≤ ux.1 := by omega
      have hdle : v - ux.1 ≤ v - uy.1 := by omega
      have : (v - ux.1) * mFun ux < (v - uy.1) * mFun uy :=
        Nat.mul_lt_mul_of_le_of_lt hdle hxy (by omega)
      omega
    have hadj_xy : (gapGcdGraph 14850).Adj ux uy :=
      hcl (Finset.mem_of_mem_erase hux) (Finset.mem_of_mem_erase huy) hne_u
    have hdu := (adj_implies_dvd_both hadj_xy hux_lt_uy).1
    exact (m_pair_dvd (by omega) hlt_ux hlt_uy hux_lt_uy (hs'_props ux hux).2 (hs'_props uy huy).2 hdu).2
  have hdvdv : ∀ x ∈ C, x ∣ v := by
    intro x hx
    rw [Finset.mem_toList] at hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hx)
    exact ⟨v - u.1, by rw [Nat.mul_comm]; exact (hm_mul u hu).symm⟩
  have hsub : ∀ x ∈ C, x ∈ upCands m1 := by
    intro x hx
    have hx_ms' : x ∈ ms' := Finset.mem_toList.mp hx
    have hx_ms : x ∈ ms := Finset.mem_of_mem_erase hx_ms'
    have hx_ne : x ≠ m1 := Finset.ne_of_mem_erase hx_ms'
    have hx_ge : m1 ≤ x := Finset.min'_le ms x hx_ms
    have hx_gt : m1 < x := by omega
    have hxv : x ∣ v := hdvdv x hx
    have hx_le : x ≤ 14850 := le_trans (Nat.le_of_dvd hv1 hxv) hv2
    have hlcm_le : Nat.lcm m1 x ≤ 14850 := le_trans (Nat.le_of_dvd hv1 (Nat.lcm_dvd hm1_dvd hxv)) hv2
    exact mem_upCands m1 x hm1_ge2 hm1_le hx_gt hx_le hlcm_le (hpair_m m1 hm1_mem x hx_ms hx_gt)
  have hadj : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → mAdj x y = true := by
    intro x hx y hy hne
    have hx_ms : x ∈ ms := Finset.mem_of_mem_erase (Finset.mem_toList.mp hx)
    have hy_ms : y ∈ ms := Finset.mem_of_mem_erase (Finset.mem_toList.mp hy)
    unfold mAdj
    by_cases hlt : x < y
    · rw [ite_eq_left hlt, beq_iff_eq]
      exact Nat.mod_eq_zero_of_dvd (hpair_m x hx_ms y hy_ms hlt)
    · have hgt : y < x := by omega
      rw [ite_eq_right hlt, ite_eq_left hgt, beq_iff_eq]
      exact Nat.mod_eq_zero_of_dvd (hpair_m y hy_ms x hx_ms hgt)
  have hchk := checkM1_all m1 hm1_ge2 hm1_le
  unfold checkM1 at hchk
  have htrue := hasLcmClique_of_subset v hv1 hv2 5 m1 (upCands m1) C hm1_dvd hnd hlen hsub hdvdv hadj
  rw [htrue] at hchk
  simp at hchk

/- ## Part 2: Pure-Kernel Non-7-Colorability of `D_14850` via 66-Vertex 11-Smooth Subgraph `H` -/

private def hVerts : List Nat := [10080, 10368, 10560, 10584, 10752, 10800, 9240, 9408, 9450, 9600, 9720, 9900, 10395, 10692, 10780, 10890, 10935, 10976, 11000, 11025, 11088, 11200, 11264, 11340, 11520, 11550, 11616, 11664, 11760, 11880, 11907, 12000, 12096, 12100, 12150, 12320, 12375, 12474, 12544, 12600, 12672, 12705, 12800, 12936, 12960, 13068, 13200, 13230, 13365, 13440, 13475, 13500, 13552, 13608, 13824, 13860, 14080, 14112, 14175, 14256, 14336, 14400, 14520, 14580, 14784, 14850]

private def edgeAdj (a b : Nat) : Bool :=
  a != b && Nat.gcd a b == (if a ≤ b then b - a else a - b)

private def mkAdj7 (uVal : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | vVal :: rest, idx =>
      (if edgeAdj uVal vVal then 1 <<< (7 * idx) else 0) ||| mkAdj7 uVal rest (idx + 1)

private def adj7Fast (u : Nat) : Nat :=
  (if u.testBit 6 then (if u.testBit 5 then 0 else (if u.testBit 4 then 0 else (if u.testBit 3 then 0 else (if u.testBit 2 then 0 else (if u.testBit 1 then 0 else (if u.testBit 0 then 732561861149303072593640632068405066950931530342913321073868500987819502253732240525279801299829676847289936137421762030402273800093696 else 93035401075281628263808003560465802785231475423464009690441471682764204719895001651405421789927142739908453904735598636359213705903210496)))))) else (if u.testBit 5 then (if u.testBit 4 then (if u.testBit 3 then (if u.testBit 2 then (if u.testBit 1 then (if u.testBit 0 then 93035401419157818743446548438724708633969366571809253528129430874516431758768467020139952758065804689307760773144645622983158997872279552 else 93767874208271713875964050848516401235944819644431089561217938726179153843466400972038948040232974424024350468041431424444897823213748224) else (if u.testBit 0 then 93041079502815352956554429321535582003270197191992757895210462260399493405015452704844812586229183499381576450716823793412906300299280384 else 726839070879319956863649541267895640237753839819903984834391781200835407147404038769726669591683378471327311873821859958000653581680640)) else (if u.testBit 1 then (if u.testBit 0 then 93767918570965832573118273182166266042355934039291861052541080140608579189483129903362046692918657419843835496526765353303158500769136640 else 93041035483976108266452757270337800871568192909176402429195930454116522568177451562455003697923538810350511706726383219870825886164975616) else (if u.testBit 0 then 726839073608322968975863098644843662993089047807705819456404140135450457926391893274722975533067474326028400757823825735219890238783488 else 726883436323264919059439438484150601225955437963800892696021222194719894918485543716161290893535208064724621855957306861959598768668672))) else (if u.testBit 2 then (if u.testBit 1 then (if u.testBit 0 then 93762239796869715170106483122968033062535685063391489328768399583514240504794351567150633544114119392224957149460398725496299436537544704 else 349312552105558665115714577312940708790880437048214900839312098708993204839609076471227713567102421013792713973064683902333878400) else (if u.testBit 0 then 5678427554879775030260859629493960494201123009663006222369660091522862902181431878347802435650029800750445813812592686731940346200064 else 726883087010712823665885884725260719501899389151561948679883072113134657137170386831390468606813681040109135811276367910380055860084736)) else (if u.testBit 1 then (if u.testBit 0 then 93035357056421559019407507228933612472449159720022023463335856940223629502111995509388432747092773218518639682656980608393944716195921920 else 78804050263056024712725616961107865561266965448417235600284234846697661689277659263104063372149569639912586197598208) else (if u.testBit 0 then 726839073587005205107316662655463950163276097657628249465192712405171610368773848567151670327636870862986964949245183093219548112879617 else 93041035137392395210225960779581733025731755197335596937587880775370300978800859123385045888784753671559254173133655557845069833481224192)))) else (if u.testBit 3 then (if u.testBit 2 then (if u.testBit 1 then (if u.testBit 0 then 166555195945428107910665434850499365652782872476391897292060754895893812034106292791406333647772503272781818825211675410432 else 93035401419136499698618775710558954721757200097479339057555911949464675098666389717933035291454748303444199914078887521372876892377464832) else (if u.testBit 0 then 44362736259724039041247370089043570226162311383810304608500076799718765868065483134714725862779641296886441032903934976135555710976 else 5678774138424984936182461172973409606241029885937435283966194467029486451525937642543762005282572814834657055448085023684641526120576)) else (if u.testBit 1 then (if u.testBit 0 then 726838724295608181753066901314063144837343741748365499260179358501111863912149560888360891257321129712903181434096510496235239925350400 else 346583711775188771033578777614195379087249979555538311914271692619004147507993014301598371705765859743744988803825569382675775488) else (if u.testBit 0 then 44362715105933116557304596416572145211463094129228260721000689385446797562431819221551549828523753474079291578601598374831967961088 else 726838724316760691638141005678271166300427382926072315314559462439560903851398971665624693464228085682751325741942509994627459920707584))) else (if u.testBit 2 then (if u.testBit 1 then (if u.testBit 0 then 346583877029172859022137885697043865610483227120575981600464895778156662835618222666071258820261001955363034551135336198209273857 else 2707686539289797304761357847619753607182669803458028356772451013513044225804116440047626167947095400633676141354435766508322816) else (if u.testBit 0 then 21153791080096777374459909076170610913016662440643228557243720868770127609676418326470916488614740009964005448800668947054592 else 93035356709837681990313447409958148220121367269606580446137019824580143224622298455090501015872391100456848076398634985554925367152607232)) else (if u.testBit 1 then (if u.testBit 0 then 726838724295606900715041444134479413469446727407750642741954688553062325634954551603353342999354679533233313592892001803907267020472320 else 5678427533724692824614154692430977082422076970484964761045918680307584877914049109898779208682856134258277661047448132186616300044288) else (if u.testBit 0 then 44362715105933037753254626946289347798931137138315012995001805468075472623719053465554870140100371642269933206421195055658541514752 else 1291125559509616340930465666523078660492513005922531797332394410032429537360371828289484578611896834507158661342777311361))))) else (if u.testBit 4 then (if u.testBit 3 then (if u.testBit 2 then (if u.testBit 1 then (if u.testBit 0 then 346583711765101857447595340840740736031216331839212653414618805865929135384554323231133264559462301151362510156885707196834250752 else 4809815209521904076080047768186749409516112308102633288447513762417075538757036953380941682301390849993990995968) else (if u.testBit 0 then 93035356709858835781393539377223830785540358526784039106403823380615570821445912261887470761506019593276721440248723865282767120595173376 else 1291124939043454312747011148790405199554542036124693336843798939116920504693900461747839657873031964365050797583719464961)) else (if u.testBit 1 then (if u.testBit 0 then 5678427533559428832421402064334556235089062267841838536619292742793869277913659825060581473573209701092081365944777907270674261475456 else 44362715105933037753292203627613720653378819770032803562235845050207625782550295625348290884272036448419735715897923124213189722112) else (if u.testBit 0 then 78804012395082457049092099855830365630354559689126002822708989358445114542498071088789944077472967570850666311057408 else 346583711765102473103648609599581092733502924196908577470339412359324147847996766724265890688937128774436842891857634860527009921))) else (if u.testBit 2 then (if u.testBit 1 then (if u.testBit 0 then 165263992202371964947500731084794288935244725689391652733865836716982565689480938199553212717855780325731168608968886976513 else 10086913586276986678343434265636767076769305478968225266456669941136167723972636871405174814059991974451997793102872576) else (if u.testBit 0 then 17917957937422465513161845571669704784087136652875477377034121168895214928160383278900688155220625063937 else 726838724295606890628127820280793492778199444961679183230440469240564040161167431473857635384380064639119992153126301500292628471627777)) else (if u.testBit 1 then (if u.testBit 0 then 1093625362391505977363351834072319049234981296181007272084043638458481778128598232936373455962505216 else 8543948143683640329587323833706624518603410331970913673092549895054519154569217349297074130141184) else (if u.testBit 0 then 118571099379011784113837122276662604713780484127282196261174817329793024927989760 else 5678427533559428832416592249125035424637823130369672345949142622810510632982788309530089107801048092369307042009701909206355339640832)))) else (if u.testBit 3 then (if u.testBit 2 then (if u.testBit 1 then (if u.testBit 0 then 44362715105933037753254626946289339321732588327203123482465426136196754830427324113976665380709691249708969272899259263572009566208 else 2293498615990075585682773564274316016794014716323583567851072490337101428219677740544806776099122771410944) else (if u.testBit 0 then 21153791001287955166461429841095059387272109695925871258774673627869419357016243119375997640936189809409409573274014659395712 else 78804012392788958424558080200287227611085815254829422912140659090526277666883763043366757964610247618576974937604225)) else (if u.testBit 1 then (if u.testBit 0 then 93035356709837681990313447409664580397274638116120395356360332818952084419248414481430406553292160196215993187532237761915257891581870081 else 5678427533559428832416592249125035424638344611579613974387227344906743433792017485438867587481210949476073803099910042346482244255873) else (if u.testBit 0 then 346583711765101857447301773017885462929586463109107298241407892251333643346584379614081449057009806722934867790108383058465931265 else 165263992197562149737978827008192759957116347841790818329528757114748506553458983545278239027816020987728098519144521007105))) else (if u.testBit 2 then (if u.testBit 1 then (if u.testBit 0 then 1291124939043454294827959586001505937164971467513990768199443515392600473612954567152415677898200435867410138015027167233 else 78804012392788958424558080200287227610159535080036966244195133521901952969839751100920058006513621524394631116111873) else (if u.testBit 0 then 346583711765101857447595340840732192604522029453381277830409224471632343759640911248888779485792741192088531913295154768439689345 else 2707685248164858261307063019660167601570830041078511521123185182668347837389275724504537753494518526877614359799024400960864385)) else (if u.testBit 1 then (if u.testBit 0 then 1291124939043454294829053211363897443127039147528170594059598535127359187045700439540927548963105592851596444122929447041 else 10086913586276986678351978213780450717098885622332009547836234810245186303687710447832423420065235828381758756696883329) else (if u.testBit 0 then 615656346818663737692381482774685594142455648224215351663856538235852651699017019170066546969310317243335492780033 else 17917957937422433684474715345268067760299669041608522958579566150663807304110659395324685930700799492224)))))))

private theorem hVerts_len : hVerts.length = 66 := by rfl

private theorem hVerts_bounds : hVerts.all (fun v => decide (1 ≤ v) && decide (v ≤ 14850)) = true := by
  decide +kernel

private theorem adj7Fast_eq_mkAdj7 :
    (List.range 66).all (fun u => adj7Fast u == mkAdj7 (hVerts.getD u 0) hVerts 0) = true := by
  decide +kernel

private theorem cl6_edges_ok :
    (List.range 6).all (fun i =>
      (List.range 6).all (fun j =>
        if i == j then true else edgeAdj (hVerts.getD i 0) (hVerts.getD j 0))) = true := by
  decide +kernel

private def checkTape : List Nat → List Nat → Bool
  | [], [] => true
  | op :: rest, S :: stack =>
      if op < 66 then
        ((S >>> (7 * op)) &&& 127 == 127) && checkTape rest stack
      else if op < 528 then
        let k := op - 66
        let u := k / 7
        let c := k % 7
        (((S >>> (7 * u)) &&& 127) ||| (1 <<< c) == 127) &&
        checkTape rest ((S ||| (adj7Fast u <<< c)) :: stack)
      else if op < 990 then
        let k := op - 528
        let u := k / 7
        let c := k % 7
        checkTape rest ((S ||| (adj7Fast u <<< c)) :: (S ||| (1 <<< (7 * u + c))) :: stack)
      else false
  | _, _ => false

private def tapeChunk0 : List Nat := [
  699, 669, 677, 693, 731, 838, 708, 156, 161, 164, 174, 205, 190, 196, 144, 263, 289, 133, 295, 261, 139, 124, 121, 252, 278,
  305, 299, 321, 37, 247, 155, 164, 19, 380, 802, 414, 268, 164, 19, 342, 872, 854, 351, 292, 260, 305, 282, 37, 393, 247,
  155, 164, 19, 414, 292, 260, 305, 282, 263, 330, 156, 161, 164, 174, 205, 190, 196, 144, 46, 275, 155, 241, 170, 19, 233,
  731, 838, 295, 259, 139, 163, 305, 278, 804, 329, 155, 245, 199, 170, 35, 343, 199, 170, 190, 246, 154, 111, 35, 378, 802,
  876, 266, 199, 170, 190, 246, 154, 111, 35, 415, 853, 777, 246, 28, 316, 245, 28, 393, 245, 155, 199, 170, 111, 35, 342,
  707, 155, 199, 170, 111, 190, 195, 175, 163, 263, 316, 292, 260, 254, 40, 246, 154, 163, 174, 851, 149, 111, 915, 330, 292,
  260, 305, 280, 263, 352, 252, 303, 287, 130, 124, 139, 192, 170, 203, 315, 320, 383, 405, 480, 437, 400, 415, 51, 457, 315,
  263, 320, 303, 252, 287, 130, 124, 139, 192, 170, 203, 305, 330, 292, 260, 280, 352, 383, 405, 414, 332, 42, 394, 144, 124,
  139, 315, 263, 287, 135, 120, 192, 170, 111, 185, 203, 320, 298, 34, 273, 155, 241, 170, 203, 195, 171, 163, 802, 267, 185,
  292, 314, 112, 325, 277, 338, 49, 342, 316, 263, 292, 325, 281, 255, 44, 219, 691, 757, 872, 266, 199, 170, 246, 154, 111,
  311, 275, 144, 128, 133, 139, 157, 174, 196, 259, 248, 225, 328, 39, 411, 725, 804, 773, 170, 338, 350, 275, 37, 315, 731,
  246, 331, 40, 275, 325, 40, 343, 199, 170, 246, 154, 111, 311, 275, 40, 266, 199, 170, 246, 154, 111, 311, 275, 55, 296,
  731, 378, 260, 351, 220, 802, 307, 142, 161, 328, 315, 246, 28, 342, 305, 280, 37, 273, 374, 260, 351, 220, 254, 773, 170,
  155, 25, 314, 325, 163, 155, 241, 170, 112, 203, 195, 171, 277, 267, 307, 140, 130, 149, 125, 179, 340, 46, 231, 731, 838,
  802, 414, 264, 199, 170, 155, 25, 342, 777, 872, 855, 243, 199, 170, 155, 111, 267, 187, 296, 40, 394, 351, 220, 296, 260,
  305, 278, 37, 414, 296, 260, 305, 278, 263, 330, 40, 316, 243, 199, 170, 155, 263, 49, 380, 705, 199, 170, 155, 802, 267,
  187, 292, 49, 342, 917, 111, 316, 263, 292, 49, 457, 327, 295, 257, 139, 263, 282, 305, 315, 40, 246, 156, 161, 164, 174,
  196, 144, 133, 201, 125, 112, 138, 190, 260, 263, 39, 275, 155, 836, 812, 703, 170, 201, 253, 220, 257, 295, 263, 276, 314,
  39, 243, 199, 170, 802, 267, 187, 292, 49, 342, 913, 316, 263, 292, 37, 455, 111, 851, 147, 130, 195, 171, 161, 253, 220,
  257, 295, 263, 276, 301, 305, 311, 323, 327, 384, 372, 407, 411, 338, 365, 401, 427, 450, 61, 393, 311, 327, 295, 257, 263
]

private def tapeChunk1 : List Nat := [
  276, 305, 322, 144, 133, 195, 33, 351, 220, 252, 292, 260, 802, 267, 49, 342, 305, 276, 37, 376, 295, 255, 161, 410, 264,
  199, 25, 673, 754, 616, 690, 731, 163, 328, 805, 380, 307, 347, 317, 215, 25, 345, 215, 25, 275, 157, 328, 805, 267, 374,
  307, 347, 311, 243, 219, 199, 220, 252, 260, 410, 55, 345, 215, 241, 203, 267, 410, 315, 453, 395, 280, 260, 378, 443, 469,
  853, 144, 174, 198, 165, 373, 425, 323, 298, 252, 358, 493, 287, 135, 365, 449, 464, 62, 393, 360, 335, 347, 252, 358, 373,
  165, 174, 144, 198, 298, 287, 135, 320, 403, 426, 304, 420, 477, 59, 233, 731, 163, 378, 260, 802, 215, 25, 342, 305, 280,
  326, 352, 315, 851, 243, 214, 220, 267, 415, 55, 393, 915, 242, 215, 252, 267, 405, 383, 437, 396, 415, 425, 324, 146, 114,
  138, 123, 117, 164, 172, 196, 19, 457, 410, 215, 242, 111, 149, 252, 267, 320, 332, 42, 270, 836, 703, 812, 254, 802, 215,
  203, 267, 397, 415, 314, 55, 342, 308, 260, 276, 37, 352, 252, 260, 776, 325, 163, 280, 267, 307, 854, 340, 215, 203, 332,
  365, 397, 368, 170, 109, 186, 407, 415, 51, 393, 303, 915, 396, 343, 201, 214, 220, 283, 320, 362, 371, 406, 415, 51, 457,
  109, 170, 410, 215, 332, 186, 203, 39, 315, 267, 853, 149, 340, 215, 203, 193, 170, 397, 368, 415, 55, 393, 802, 215, 203,
  364, 397, 415, 454, 325, 163, 280, 307, 303, 283, 320, 368, 170, 109, 406, 51, 342, 308, 276, 37, 243, 214, 804, 308, 260,
  276, 37, 343, 199, 267, 307, 352, 220, 252, 260, 415, 913, 314, 37, 454, 311, 37, 378, 802, 215, 241, 203, 267, 415, 853,
  149, 193, 170, 315, 453, 395, 280, 368, 425, 323, 303, 252, 469, 493, 287, 130, 365, 449, 459, 505, 356, 171, 163, 325, 352,
  220, 383, 407, 430, 482, 64, 393, 360, 335, 315, 352, 252, 495, 915, 395, 280, 368, 170, 426, 304, 260, 408, 157, 174, 149,
  193, 303, 287, 130, 320, 328, 358, 420, 438, 469, 477, 59, 454, 325, 163, 280, 404, 384, 171, 395, 426, 304, 260, 438, 459,
  220, 469, 477, 59, 342, 304, 260, 280, 267, 325, 163, 352, 315, 850, 243, 214, 220, 252, 415, 55, 393, 915, 241, 252, 405,
  383, 438, 395, 415, 425, 324, 146, 138, 123, 114, 117, 165, 171, 196, 31, 457, 410, 215, 241, 252, 332, 42, 156, 690, 731,
  161, 328, 805, 243, 219, 199, 165, 35, 345, 215, 245, 199, 165, 35, 273, 157, 328, 805, 836, 703, 165, 174, 144, 317, 215,
  205, 185, 196, 267, 347, 254, 220, 260, 335, 397, 371, 410, 55, 243, 219, 199, 165, 174, 144, 133, 187, 196, 267, 311, 410,
  55, 380, 260, 872, 913, 243, 219, 35, 453, 241, 165, 174, 144, 317, 215, 205, 185, 196, 267, 335, 395, 282, 371, 441, 471
]

private def tapeChunk2 : List Nat := [
  853, 425, 323, 298, 254, 358, 493, 289, 133, 365, 449, 462, 62, 393, 298, 254, 320, 358, 360, 289, 133, 347, 220, 403, 426,
  304, 422, 477, 59, 414, 268, 215, 199, 25, 345, 215, 241, 165, 35, 231, 731, 161, 380, 260, 802, 243, 219, 199, 165, 174,
  187, 196, 31, 342, 305, 282, 326, 350, 317, 851, 243, 214, 267, 49, 393, 410, 215, 242, 164, 205, 186, 254, 267, 332, 42,
  270, 836, 703, 165, 812, 254, 260, 776, 112, 146, 325, 161, 171, 282, 267, 307, 453, 373, 393, 301, 198, 201, 123, 214, 220,
  283, 320, 345, 49, 317, 267, 410, 215, 205, 185, 335, 39, 352, 252, 802, 876, 268, 201, 21, 415, 215, 205, 185, 267, 335,
  315, 111, 124, 147, 195, 171, 161, 369, 47, 342, 310, 260, 276, 37, 243, 812, 729, 872, 219, 342, 310, 260, 276, 37, 415,
  214, 342, 310, 260, 276, 37, 268, 214, 199, 165, 187, 342, 310, 260, 276, 37, 352, 802, 219, 199, 165, 187, 267, 49, 342,
  310, 260, 276, 37, 380, 802, 414, 268, 215, 199, 25, 342, 304, 260, 282, 267, 325, 161, 350, 317, 410, 215, 241, 165, 205,
  185, 38, 296, 616, 731, 163, 838, 228, 804, 308, 139, 260, 278, 37, 343, 307, 140, 260, 347, 314, 327, 280, 855, 410, 457,
  109, 243, 219, 130, 199, 47, 394, 243, 219, 130, 146, 172, 199, 170, 109, 55, 378, 347, 803, 228, 219, 25, 342, 315, 327,
  228, 306, 139, 260, 280, 855, 914, 405, 387, 252, 411, 219, 220, 243, 267, 332, 42, 457, 243, 219, 220, 267, 461, 484, 872,
  634, 149, 124, 300, 319, 287, 130, 121, 192, 170, 203, 829, 334, 358, 360, 397, 469, 472, 429, 440, 403, 432, 64, 370, 387,
  252, 899, 397, 429, 446, 469, 58, 440, 403, 934, 397, 429, 469, 495, 360, 334, 444, 500, 358, 432, 64, 476, 927, 334, 360,
  397, 446, 499, 423, 420, 491, 507, 182, 502, 64, 467, 332, 362, 395, 420, 429, 444, 61, 174, 298, 287, 130, 149, 36, 411,
  332, 42, 394, 144, 174, 243, 219, 133, 220, 267, 284, 302, 36, 270, 229, 836, 350, 802, 219, 241, 203, 254, 267, 314, 325,
  163, 280, 260, 307, 140, 130, 401, 393, 362, 49, 342, 308, 260, 276, 37, 378, 346, 328, 315, 267, 340, 219, 221, 241, 203,
  411, 335, 365, 449, 457, 391, 56, 156, 626, 619, 732, 776, 691, 245, 109, 146, 126, 142, 130, 175, 219, 193, 19, 231, 243,
  267, 327, 276, 340, 205, 21, 315, 243, 231, 267, 346, 376, 260, 410, 219, 200, 187, 221, 335, 39, 273, 836, 347, 314, 327,
  228, 243, 219, 203, 39, 376, 228, 243, 219, 203, 260, 267, 342, 124, 304, 278, 37, 161, 731, 838, 260, 872, 804, 315, 347,
  327, 55, 343, 228, 243, 205, 21, 414, 809, 804, 315, 327, 394, 370, 452, 111, 243, 263, 219, 187, 203, 23, 343, 228, 243
]

private def tapeChunk3 : List Nat := [
  28, 350, 444, 802, 231, 243, 28, 342, 312, 327, 394, 370, 455, 111, 243, 219, 266, 200, 23, 378, 347, 803, 228, 219, 203,
  25, 342, 315, 327, 228, 243, 219, 203, 124, 220, 267, 280, 306, 260, 452, 111, 411, 332, 365, 394, 370, 386, 395, 405, 53,
  270, 174, 147, 243, 231, 267, 802, 205, 21, 342, 315, 346, 327, 276, 306, 44, 165, 619, 732, 691, 836, 350, 328, 311, 245,
  111, 11, 378, 260, 346, 802, 219, 221, 873, 365, 335, 315, 111, 126, 11, 414, 266, 199, 25, 342, 304, 280, 37, 231, 836,
  350, 773, 243, 267, 916, 112, 146, 175, 327, 276, 340, 124, 142, 219, 192, 19, 455, 111, 147, 174, 802, 124, 219, 130, 121,
  192, 19, 342, 306, 260, 276, 327, 855, 301, 283, 198, 36, 394, 192, 205, 214, 135, 139, 287, 302, 36, 314, 112, 146, 175,
  327, 340, 124, 142, 373, 393, 384, 397, 49, 376, 260, 802, 414, 264, 219, 185, 19, 342, 304, 278, 37, 273, 174, 144, 836,
  347, 773, 243, 228, 219, 133, 220, 254, 267, 914, 411, 335, 343, 199, 187, 196, 365, 401, 391, 424, 499, 462, 449, 465, 487,
  768, 260, 276, 283, 407, 383, 328, 59, 307, 943, 328, 386, 48, 482, 327, 276, 371, 386, 48, 454, 112, 327, 276, 343, 199,
  187, 196, 335, 386, 359, 371, 394, 397, 403, 410, 426, 306, 260, 323, 298, 283, 432, 441, 465, 485, 64, 314, 112, 327, 228,
  343, 855, 387, 248, 226, 215, 25, 394, 371, 386, 913, 243, 219, 133, 199, 187, 196, 220, 254, 267, 276, 332, 359, 397, 410,
  57, 452, 405, 306, 260, 276, 424, 283, 196, 323, 298, 441, 485, 495, 365, 49, 376, 228, 260, 804, 304, 278, 37, 343, 872,
  773, 243, 219, 133, 199, 187, 196, 267, 335, 347, 220, 254, 401, 371, 454, 112, 327, 276, 307, 142, 393, 298, 324, 360, 285,
  381, 403, 416, 51, 314, 112, 327, 276, 307, 451, 243, 219, 133, 142, 199, 187, 196, 267, 332, 347, 220, 254, 365, 394, 47,
  414, 264, 219, 133, 185, 19, 161, 731, 174, 838, 260, 872, 804, 315, 111, 243, 55, 343, 228, 243, 219, 199, 187, 196, 144,
  133, 267, 307, 142, 314, 55, 414, 776, 112, 144, 243, 266, 228, 39, 315, 111, 243, 28, 378, 347, 803, 228, 219, 220, 245,
  111, 35, 342, 315, 111, 243, 228, 219, 220, 267, 306, 260, 280, 327, 452, 411, 332, 187, 365, 394, 370, 386, 395, 203, 124,
  192, 405, 53, 270, 691, 836, 260, 350, 802, 219, 873, 365, 449, 853, 147, 111, 8, 394, 497, 130, 426, 308, 276, 328, 311,
  245, 55, 414, 266, 199, 25, 342, 308, 276, 37, 378, 346, 328, 315, 111, 147, 123, 39, 231, 836, 350, 773, 243, 267, 916,
  112, 146, 171, 254, 327, 276, 340, 124, 142, 219, 196, 199, 187, 335, 373, 358, 300, 306, 260, 283, 384, 393, 324, 362, 49
]

private def tapeChunk4 : List Nat := [
  455, 111, 147, 802, 124, 219, 130, 121, 199, 187, 195, 171, 254, 335, 411, 365, 394, 47, 342, 306, 260, 276, 327, 855, 324,
  872, 219, 130, 124, 121, 199, 187, 38, 411, 333, 366, 130, 21, 394, 323, 370, 386, 405, 438, 397, 49, 314, 112, 146, 171,
  254, 913, 243, 267, 327, 276, 340, 124, 142, 219, 196, 199, 187, 302, 332, 359, 43, 453, 241, 325, 340, 124, 142, 205, 196,
  215, 185, 267, 47, 376, 802, 414, 264, 219, 185, 19, 342, 304, 260, 278, 267, 325, 315, 40, 212, 754, 690, 215, 731, 161,
  155, 245, 199, 165, 111, 174, 18, 273, 155, 157, 241, 165, 174, 196, 19, 231, 155, 731, 161, 380, 260, 802, 215, 25, 342,
  305, 282, 326, 915, 242, 164, 201, 21, 455, 316, 263, 49, 270, 836, 703, 165, 201, 214, 804, 310, 260, 252, 276, 37, 345,
  267, 49, 243, 214, 199, 165, 804, 310, 260, 276, 37, 345, 267, 49, 380, 802, 215, 199, 25, 342, 304, 260, 282, 267, 325,
  161, 315, 351, 388, 243, 55, 295, 676, 873, 691, 728, 199, 165, 246, 154, 111, 157, 174, 196, 270, 149, 123, 133, 139, 311,
  55, 268, 804, 773, 165, 333, 350, 270, 37, 315, 731, 161, 155, 25, 270, 325, 40, 343, 199, 165, 246, 154, 111, 157, 174,
  196, 270, 149, 123, 133, 139, 311, 40, 231, 155, 268, 342, 731, 161, 243, 199, 165, 174, 196, 285, 315, 111, 347, 327, 277,
  310, 44, 270, 913, 243, 199, 165, 315, 111, 327, 276, 346, 225, 252, 333, 380, 257, 34, 455, 311, 165, 111, 243, 199, 327,
  276, 333, 350, 465, 450, 374, 855, 366, 133, 149, 322, 195, 303, 306, 139, 261, 283, 370, 387, 396, 405, 53, 394, 147, 135,
  195, 171, 161, 253, 220, 301, 323, 365, 384, 372, 396, 407, 59, 415, 691, 266, 199, 165, 246, 154, 111, 157, 174, 196, 270,
  149, 123, 133, 139, 311, 328, 39, 231, 155, 264, 199, 25, 215, 872, 690, 731, 161, 155, 245, 199, 165, 111, 35, 273, 155,
  157, 241, 165, 174, 196, 19, 231, 155, 268, 342, 731, 161, 242, 164, 19, 270, 241, 165, 19, 415, 690, 266, 199, 165, 190,
  246, 154, 111, 157, 29, 231, 155, 263, 164, 19, 240, 754, 690, 673, 728, 731, 804, 215, 25, 345, 774, 839, 308, 260, 282,
  350, 328, 393, 49, 378, 307, 260, 282, 284, 349, 329, 156, 13, 314, 215, 25, 272, 804, 215, 241, 205, 165, 185, 317, 836,
  872, 337, 364, 347, 252, 260, 393, 298, 283, 397, 370, 455, 111, 156, 171, 161, 325, 282, 308, 320, 422, 51, 414, 333, 350,
  42, 378, 851, 283, 310, 346, 329, 156, 147, 111, 124, 139, 130, 157, 15, 393, 410, 337, 360, 284, 301, 195, 249, 40, 345,
  773, 243, 199, 216, 329, 156, 157, 165, 175, 144, 133, 198, 323, 298, 248, 221, 40, 312, 836, 308, 260, 350, 325, 282, 393
]

private def tapeChunk5 : List Nat := [
  320, 241, 170, 154, 111, 124, 19, 378, 304, 260, 282, 284, 346, 329, 156, 157, 164, 201, 25, 267, 872, 616, 731, 163, 328,
  915, 244, 215, 839, 805, 310, 280, 260, 317, 109, 149, 164, 205, 186, 347, 252, 371, 393, 298, 174, 196, 286, 320, 360, 335,
  395, 51, 345, 308, 138, 125, 260, 282, 315, 347, 252, 393, 403, 945, 437, 399, 199, 425, 319, 149, 109, 170, 186, 196, 286,
  303, 367, 50, 484, 472, 399, 53, 378, 345, 307, 138, 125, 260, 315, 347, 252, 393, 395, 203, 373, 383, 403, 420, 425, 319,
  149, 109, 164, 18, 457, 315, 39, 272, 836, 703, 915, 777, 347, 252, 260, 855, 804, 215, 364, 495, 770, 429, 399, 205, 124,
  165, 185, 338, 116, 132, 142, 144, 157, 177, 298, 283, 320, 331, 276, 358, 370, 50, 310, 298, 283, 320, 427, 401, 203, 370,
  50, 345, 308, 325, 163, 282, 399, 201, 125, 138, 216, 220, 403, 440, 425, 319, 149, 109, 170, 196, 283, 303, 370, 50, 394,
  144, 342, 215, 370, 399, 205, 124, 165, 185, 338, 116, 421, 425, 323, 298, 465, 497, 132, 283, 365, 461, 220, 449, 485, 64,
  317, 165, 111, 325, 163, 171, 854, 342, 215, 332, 191, 203, 347, 252, 260, 365, 370, 401, 280, 310, 421, 425, 61, 393, 804,
  215, 332, 191, 203, 364, 347, 252, 260, 298, 283, 401, 280, 310, 440, 469, 370, 420, 425, 61, 343, 310, 280, 260, 347, 252,
  298, 283, 320, 401, 201, 128, 144, 216, 133, 220, 362, 426, 53, 457, 315, 325, 163, 342, 215, 347, 252, 260, 393, 364, 495,
  927, 338, 461, 220, 491, 448, 440, 484, 476, 310, 51, 469, 397, 370, 420, 429, 308, 282, 403, 440, 449, 59, 243, 216, 913,
  331, 157, 315, 39, 457, 325, 163, 315, 39, 378, 804, 215, 241, 855, 360, 338, 315, 347, 252, 495, 915, 766, 260, 429, 395,
  370, 403, 420, 440, 469, 477, 513, 479, 163, 37, 310, 298, 287, 320, 423, 401, 203, 403, 902, 633, 163, 325, 280, 370, 420,
  484, 444, 469, 58, 177, 144, 132, 138, 128, 111, 157, 165, 185, 195, 260, 331, 358, 484, 444, 469, 58, 442, 255, 163, 171,
  280, 325, 59, 457, 325, 163, 461, 220, 484, 440, 444, 469, 472, 310, 51, 394, 144, 315, 453, 395, 425, 323, 298, 252, 493,
  287, 132, 195, 365, 461, 449, 505, 359, 171, 163, 138, 128, 111, 203, 325, 347, 59, 345, 304, 260, 325, 163, 315, 347, 453,
  241, 252, 393, 395, 403, 484, 931, 475, 124, 139, 203, 425, 319, 149, 195, 215, 287, 130, 121, 303, 443, 280, 493, 363, 332,
  186, 170, 370, 358, 420, 430, 447, 464, 64, 471, 370, 332, 358, 440, 425, 319, 149, 287, 195, 215, 203, 303, 363, 130, 117,
  125, 109, 138, 170, 186, 420, 444, 56, 156, 677, 626, 706, 731, 161, 328, 915, 839, 260, 805, 205, 186, 310, 138, 125, 280
]

private def tapeChunk6 : List Nat := [
  317, 347, 252, 371, 393, 298, 174, 178, 196, 144, 112, 133, 286, 320, 360, 335, 395, 51, 345, 203, 308, 282, 315, 109, 147,
  347, 252, 373, 393, 383, 395, 420, 425, 319, 198, 33, 378, 345, 203, 307, 260, 315, 109, 147, 347, 252, 373, 393, 383, 395,
  420, 425, 319, 198, 33, 455, 109, 147, 317, 39, 273, 144, 112, 157, 174, 317, 328, 343, 205, 186, 196, 850, 347, 248, 223,
  377, 260, 365, 397, 55, 393, 836, 347, 248, 223, 298, 363, 133, 283, 320, 332, 397, 371, 422, 426, 310, 276, 403, 451, 462,
  471, 117, 125, 138, 182, 477, 441, 481, 61, 377, 260, 360, 335, 347, 248, 223, 298, 286, 133, 462, 495, 506, 383, 371, 484,
  444, 453, 395, 282, 304, 320, 422, 51, 245, 205, 186, 342, 317, 332, 850, 272, 144, 111, 175, 157, 195, 329, 347, 248, 223,
  378, 260, 365, 397, 55, 393, 364, 347, 374, 272, 144, 111, 132, 175, 157, 195, 248, 223, 298, 283, 320, 329, 458, 453, 370,
  399, 422, 51, 165, 619, 734, 175, 144, 329, 913, 245, 111, 317, 342, 332, 191, 199, 347, 248, 223, 393, 298, 364, 56, 453,
  804, 836, 347, 248, 223, 245, 111, 855, 364, 132, 495, 770, 260, 429, 399, 403, 440, 513, 138, 126, 181, 484, 448, 472, 471,
  332, 191, 199, 317, 298, 283, 320, 370, 416, 458, 503, 518, 65, 310, 276, 298, 283, 320, 403, 427, 401, 199, 191, 332, 317,
  370, 416, 458, 469, 64, 394, 311, 338, 185, 205, 370, 399, 425, 323, 298, 465, 497, 132, 283, 195, 365, 56, 378, 260, 955,
  365, 394, 311, 245, 111, 338, 185, 205, 347, 248, 223, 370, 395, 282, 304, 421, 425, 323, 298, 287, 132, 440, 449, 462, 57,
  495, 808, 249, 223, 317, 38, 347, 248, 223, 245, 111, 946, 766, 282, 395, 205, 185, 338, 311, 370, 429, 393, 50, 310, 276,
  401, 199, 191, 332, 317, 365, 370, 388, 51, 485, 766, 282, 395, 205, 185, 338, 311, 370, 429, 393, 50, 310, 276, 401, 199,
  191, 332, 317, 365, 370, 388, 51, 345, 311, 245, 111, 199, 191, 335, 347, 248, 223, 373, 393, 320, 383, 399, 374, 308, 260,
  364, 132, 426, 416, 443, 276, 403, 464, 465, 477, 59, 273, 174, 144, 328, 913, 244, 112, 317, 343, 393, 836, 347, 248, 223,
  298, 363, 133, 283, 320, 332, 191, 199, 462, 471, 397, 371, 422, 426, 310, 276, 403, 477, 441, 481, 61, 377, 260, 360, 335,
  347, 248, 223, 298, 286, 133, 462, 449, 471, 397, 371, 422, 423, 310, 138, 125, 182, 276, 320, 403, 441, 477, 481, 61, 453,
  805, 836, 347, 248, 223, 244, 112, 401, 199, 191, 276, 371, 393, 363, 133, 332, 57, 377, 260, 955, 365, 394, 311, 244, 112,
  347, 248, 223, 371, 395, 205, 185, 282, 304, 421, 425, 323, 298, 286, 133, 441, 449, 462, 471, 59, 495, 808, 249, 223, 317
]

private def tapeChunk7 : List Nat := [
  335, 365, 46, 347, 248, 223, 244, 112, 946, 766, 282, 395, 205, 185, 429, 393, 320, 360, 403, 420, 373, 311, 335, 358, 383,
  433, 441, 57, 310, 276, 401, 199, 191, 403, 423, 393, 298, 286, 133, 138, 125, 58, 485, 766, 282, 395, 205, 185, 429, 393,
  320, 360, 383, 403, 420, 373, 311, 335, 358, 433, 441, 57, 310, 276, 401, 199, 191, 423, 393, 298, 286, 133, 138, 125, 182,
  320, 360, 335, 383, 403, 420, 367, 317, 358, 433, 441, 57, 345, 311, 244, 112, 335, 347, 248, 223, 393, 320, 836, 307, 260,
  364, 132, 124, 399, 51, 377, 260, 304, 282, 427, 395, 53, 161, 731, 174, 328, 915, 805, 244, 112, 144, 317, 347, 252, 377,
  260, 310, 138, 125, 133, 178, 280, 393, 298, 286, 320, 360, 335, 403, 423, 401, 53, 345, 315, 111, 25, 455, 111, 25, 272,
  171, 325, 915, 836, 260, 809, 252, 241, 946, 770, 282, 399, 205, 185, 342, 338, 315, 111, 370, 440, 448, 465, 478, 425, 61,
  310, 280, 401, 203, 342, 124, 139, 180, 403, 440, 448, 465, 338, 116, 133, 144, 185, 315, 111, 365, 46, 485, 770, 282, 399,
  205, 185, 342, 338, 315, 111, 370, 440, 465, 64, 310, 280, 401, 203, 342, 124, 139, 180, 440, 854, 144, 133, 317, 332, 191,
  116, 365, 370, 421, 425, 61, 393, 298, 364, 130, 121, 147, 111, 185, 38, 350, 249, 317, 342, 332, 191, 365, 46, 378, 347,
  252, 241, 855, 804, 360, 338, 185, 315, 111, 370, 495, 766, 260, 429, 395, 403, 420, 440, 469, 477, 485, 63, 310, 280, 298,
  287, 320, 403, 423, 401, 203, 124, 116, 132, 10, 345, 203, 304, 260, 315, 111, 124, 395, 946, 931, 475, 425, 319, 147, 287,
  303, 195, 443, 280, 403, 493, 363, 130, 121, 185, 38, 471, 116, 370, 332, 191, 358, 363, 133, 144, 284, 303, 195, 320, 426,
  53, 485, 383, 403, 440, 425, 319, 147, 287, 303, 195, 469, 477, 509, 521, 496, 130, 121, 185, 335, 360, 56, 394, 315, 111,
  342, 370, 395, 425, 493, 365, 461, 220, 449, 485, 440, 469, 477, 514, 766, 260, 606, 323, 298, 287, 132, 195, 505, 359, 52,
  147, 124, 195, 522, 323, 298, 287, 407, 383, 505, 359, 52, 310, 280, 600, 126, 144, 132, 181, 205, 185, 323, 298, 287, 195,
  338, 488, 505, 359, 52, 139, 180, 508, 407, 383, 505, 298, 287, 130, 147, 65, 455, 111, 241, 317, 342, 332, 191, 203, 124,
  116, 393, 364, 132, 142, 347, 252, 298, 283, 308, 282, 320, 374, 260, 397, 370, 422, 51, 216, 805, 836, 734, 310, 325, 161,
  260, 280, 317, 347, 220, 252, 393, 362, 453, 241, 165, 171, 298, 283, 320, 401, 201, 125, 112, 138, 144, 133, 181, 403, 426,
  53, 273, 157, 328, 347, 220, 251, 172, 146, 124, 164, 205, 196, 243, 260, 317, 393, 297, 284, 36, 377, 731, 161, 243, 260
]

private def tapeChunk8 : List Nat := [
  284, 133, 310, 138, 125, 144, 112, 174, 178, 280, 317, 328, 55, 273, 157, 260, 328, 913, 243, 317, 393, 955, 284, 133, 318,
  300, 172, 146, 124, 142, 34, 495, 360, 284, 133, 318, 300, 172, 146, 124, 142, 34, 453, 241, 165, 174, 144, 133, 249, 220,
  40, 345, 773, 165, 335, 734, 329, 157, 175, 144, 133, 347, 220, 26, 273, 157, 174, 144, 133, 243, 328, 55, 315, 731, 161,
  243, 328, 55, 272, 325, 161, 347, 220, 252, 453, 241, 165, 111, 171, 393, 836, 260, 308, 282, 399, 201, 126, 130, 11, 378,
  304, 260, 395, 946, 931, 475, 425, 319, 147, 124, 130, 121, 198, 33, 471, 370, 332, 358, 362, 440, 425, 319, 147, 124, 116,
  9, 485, 383, 403, 440, 425, 319, 147, 124, 130, 121, 198, 33, 412, 215, 805, 374, 734, 241, 205, 165, 185, 310, 317, 325,
  280, 260, 333, 40, 273, 156, 157, 328, 347, 365, 394, 311, 165, 174, 144, 244, 112, 248, 223, 338, 185, 205, 397, 371, 424,
  407, 383, 452, 462, 449, 465, 485, 441, 495, 487, 505, 298, 359, 52, 345, 836, 734, 308, 260, 703, 203, 397, 424, 283, 914,
  315, 325, 282, 347, 252, 332, 393, 320, 364, 408, 161, 156, 111, 124, 165, 171, 191, 116, 132, 142, 383, 441, 449, 59, 455,
  156, 165, 35, 245, 156, 144, 111, 199, 165, 191, 311, 329, 157, 175, 333, 40, 273, 156, 157, 307, 260, 328, 347, 311, 38,
  378, 731, 307, 260, 851, 287, 315, 244, 328, 40, 393, 774, 332, 349, 329, 156, 13, 315, 244, 328, 347, 252, 332, 42, 272,
  304, 260, 703, 203, 851, 287, 315, 325, 40, 393, 774, 170, 154, 111, 124, 325, 40, 315, 325, 347, 252, 332, 42, 245, 156,
  144, 111, 199, 165, 191, 311, 329, 157, 175, 282, 333, 40, 212, 728, 731, 161, 155, 328, 345, 839, 260, 282, 308, 872, 316,
  392, 347, 453, 244, 215, 199, 165, 18, 414, 312, 164, 201, 216, 25, 378, 307, 260, 282, 284, 437, 425, 400, 391, 243, 199,
  165, 174, 196, 216, 133, 316, 36, 272, 804, 215, 199, 165, 190, 246, 154, 111, 157, 15, 345, 836, 308, 260, 859, 199, 165,
  773, 705, 216, 196, 171, 161, 155, 37, 246, 154, 111, 124, 157, 15, 316, 243, 216, 196, 171, 161, 155, 325, 282, 319, 46,
  400, 851, 283, 412, 215, 199, 165, 190, 246, 154, 111, 124, 149, 139, 157, 15, 392, 872, 913, 316, 243, 199, 165, 195, 21,
  453, 773, 165, 246, 154, 111, 124, 157, 15, 316, 241, 165, 195, 201, 21, 412, 215, 199, 165, 190, 195, 246, 154, 111, 124,
  157, 15, 378, 304, 260, 282, 284, 850, 774, 164, 201, 216, 133, 125, 196, 172, 149, 138, 246, 112, 12, 316, 243, 199, 165,
  216, 133, 196, 36, 393, 773, 165, 243, 199, 216, 133, 196, 36, 312, 164, 201, 25, 267, 872, 616, 157, 272, 172, 149, 164
]

private def tapeChunk9 : List Nat := [
  243, 203, 195, 21, 155, 677, 626, 186, 203, 244, 193, 315, 109, 269, 161, 174, 328, 345, 393, 303, 320, 347, 369, 55, 165,
  185, 203, 804, 241, 195, 315, 111, 272, 325, 161, 171, 338, 453, 370, 855, 347, 836, 260, 252, 364, 401, 280, 310, 298, 283,
  320, 403, 420, 51, 378, 360, 495, 766, 260, 252, 429, 395, 403, 420, 440, 469, 477, 485, 63, 310, 280, 298, 287, 320, 403,
  423, 401, 420, 946, 440, 444, 469, 58, 485, 383, 461, 504, 65, 394, 395, 378, 425, 469, 493, 365, 347, 461, 449, 485, 440,
  477, 488, 766, 260, 252, 963, 302, 319, 147, 65, 505, 298, 287, 323, 359, 383, 430, 64, 310, 280, 600, 128, 181, 508, 407,
  383, 525, 144, 323, 298, 287, 132, 505, 252, 359, 430, 64, 139, 180, 508, 407, 383, 525, 144, 133, 284, 302, 36, 345, 335,
  773, 244, 112, 192, 273, 157, 174, 328, 393, 347, 453, 371, 358, 395, 282, 377, 260, 248, 304, 422, 433, 441, 425, 319, 149,
  286, 303, 471, 484, 64, 315, 111, 124, 241, 195, 272, 325, 161, 171, 369, 55, 216, 805, 311, 165, 243, 199, 187, 196, 328,
  55, 345, 773, 165, 335, 734, 329, 157, 175, 192, 369, 55, 273, 157, 174, 243, 328, 55, 315, 731, 161, 243, 328, 55, 272,
  325, 161, 453, 241, 165, 111, 171, 196, 201, 126, 130, 149, 185, 283, 308, 282, 335, 43, 412, 215, 805, 199, 165, 17, 345,
  836, 734, 308, 260, 703, 165, 185, 203, 195, 315, 333, 351, 325, 161, 155, 111, 124, 121, 171, 282, 364, 389, 283, 397, 51,
  245, 155, 199, 165, 17, 273, 155, 157, 307, 260, 328, 851, 283, 311, 165, 174, 149, 185, 196, 19, 393, 347, 311, 38, 378,
  731, 161, 155, 307, 260, 328, 851, 287, 315, 244, 109, 164, 18, 393, 347, 315, 244, 109, 164, 186, 203, 193, 174, 252, 287,
  303, 320, 332, 42, 272, 304, 260, 703, 165, 185, 203, 195, 315, 333, 851, 287, 425, 323, 303, 325, 161, 155, 111, 124, 121,
  171, 351, 360, 61, 393, 346, 42, 245, 155, 199, 165, 17, 231, 836, 732, 267, 673, 156, 872, 804, 215, 241, 165, 205, 185,
  310, 276, 37, 345, 307, 260, 397, 427, 283, 853, 147, 350, 311, 165, 111, 198, 199, 243, 216, 130, 124, 121, 142, 187, 323,
  301, 328, 335, 373, 443, 276, 407, 383, 59, 393, 320, 408, 440, 325, 161, 282, 455, 314, 109, 164, 25, 412, 802, 215, 811,
  325, 161, 282, 307, 260, 397, 438, 455, 317, 332, 368, 164, 174, 147, 205, 186, 193, 244, 109, 393, 320, 364, 283, 301, 248,
  221, 408, 422, 427, 449, 458, 471, 117, 125, 130, 481, 61, 350, 365, 394, 311, 165, 244, 112, 11, 345, 307, 260, 854, 146,
  283, 311, 165, 112, 198, 243, 55, 393, 773, 165, 328, 333, 350, 362, 214, 449, 915, 244, 112, 11, 455, 111, 147, 132, 243
]

private def tapeChunk10 : List Nat := [
  36, 315, 349, 325, 161, 282, 320, 438, 397, 55, 212, 155, 872, 804, 215, 241, 165, 19, 345, 307, 260, 397, 427, 283, 853,
  495, 913, 243, 216, 315, 323, 303, 328, 351, 354, 43, 455, 311, 165, 43, 393, 320, 408, 440, 325, 161, 282, 455, 314, 109,
  164, 25, 412, 802, 215, 199, 165, 17, 345, 307, 260, 854, 283, 311, 165, 195, 149, 138, 243, 55, 393, 773, 165, 328, 333,
  350, 362, 214, 369, 387, 396, 443, 276, 449, 455, 111, 243, 199, 187, 121, 322, 149, 138, 123, 195, 283, 303, 404, 51, 315,
  349, 325, 161, 282, 320, 438, 397, 55, 272, 260, 725, 804, 215, 414, 703, 170, 19, 246, 156, 164, 205, 190, 207, 175, 144,
  124, 121, 157, 195, 248, 330, 332, 350, 317, 46, 345, 305, 874, 215, 199, 170, 155, 25, 414, 397, 199, 170, 155, 207, 243,
  216, 196, 171, 252, 283, 323, 303, 325, 282, 315, 55, 267, 872, 804, 215, 703, 777, 855, 347, 252, 364, 495, 915, 401, 200,
  170, 155, 20, 457, 155, 20, 394, 397, 427, 456, 156, 165, 20, 317, 165, 205, 185, 38, 242, 673, 156, 147, 111, 164, 172,
  205, 186, 195, 397, 913, 326, 350, 248, 317, 332, 365, 46, 455, 317, 332, 393, 364, 347, 325, 161, 320, 370, 422, 427, 471,
  117, 123, 132, 440, 449, 481, 61, 212, 155, 164, 19, 345, 305, 397, 854, 283, 311, 335, 426, 443, 276, 407, 55, 393, 913,
  315, 347, 330, 156, 20, 455, 311, 335, 408, 440, 427, 283, 320, 242, 170, 155, 20, 412, 802, 215, 241, 205, 165, 185, 211,
  156, 310, 325, 161, 171, 277, 338, 315, 40, 345, 305, 900, 397, 427, 283, 851, 495, 773, 243, 214, 199, 323, 37, 315, 351,
  325, 282, 364, 448, 456, 156, 147, 161, 207, 111, 164, 15, 393, 320, 408, 913, 242, 199, 170, 50, 455, 449, 481, 494, 521,
  773, 242, 170, 155, 20, 312, 215, 241, 170, 155, 20, 443, 276, 788, 673, 156, 350, 311, 165, 243, 199, 214, 333, 449, 455,
  111, 465, 481, 407, 387, 389, 147, 132, 171, 161, 249, 323, 397, 370, 358, 427, 61, 212, 155, 773, 165, 243, 199, 187, 214,
  333, 121, 455, 111, 449, 350, 465, 481, 407, 387, 389, 397, 370, 358, 427, 61, 315, 351, 389, 397, 370, 427, 283, 407, 448,
  451, 243, 41, 330, 156, 207, 164, 175, 144, 157, 201, 21, 377, 731, 260, 802, 267, 49, 345, 305, 282, 872, 267, 437, 397,
  427, 286, 215, 393, 320, 408, 161, 916, 242, 199, 170, 155, 20, 455, 314, 242, 199, 170, 113, 12, 414, 263, 851, 776, 215,
  199, 170, 155, 25, 315, 351, 915, 395, 201, 216, 246, 156, 161, 164, 207, 111, 123, 133, 11, 454, 326, 212, 155, 109, 161,
  164, 201, 25, 392, 286, 215, 199, 170, 155, 190, 193, 20, 270, 267, 410, 345, 304, 260, 282, 437, 397, 427, 286, 215, 673
]

private def tapeChunk11 : List Nat := [
  156, 328, 455, 311, 165, 111, 25, 212, 155, 328, 455, 311, 165, 43, 295, 669, 691, 216, 872, 266, 345, 199, 170, 196, 246,
  154, 111, 123, 133, 149, 139, 311, 272, 37, 411, 725, 805, 836, 349, 273, 258, 448, 703, 170, 19, 246, 156, 157, 37, 377,
  346, 225, 273, 251, 255, 163, 140, 130, 155, 171, 170, 35, 345, 773, 170, 335, 350, 272, 37, 315, 731, 246, 328, 40, 272,
  325, 40, 266, 731, 246, 317, 164, 205, 196, 340, 285, 321, 46, 272, 802, 836, 259, 310, 139, 350, 365, 394, 311, 170, 199,
  196, 144, 133, 128, 171, 163, 37, 378, 255, 310, 139, 277, 346, 225, 252, 317, 164, 177, 161, 37, 345, 199, 170, 196, 171,
  246, 154, 111, 123, 133, 149, 139, 163, 252, 255, 311, 37, 231, 731, 838, 258, 142, 161, 305, 804, 215, 246, 156, 164, 174,
  205, 190, 196, 31, 345, 776, 215, 199, 170, 155, 25, 315, 349, 327, 282, 916, 410, 264, 199, 170, 113, 12, 456, 156, 111,
  164, 174, 201, 25, 377, 257, 142, 161, 305, 282, 350, 803, 216, 246, 156, 164, 174, 26, 345, 314, 215, 199, 170, 155, 25,
  272, 836, 257, 350, 773, 170, 155, 243, 199, 216, 196, 171, 253, 220, 263, 345, 305, 303, 323, 327, 389, 149, 139, 184, 161,
  387, 407, 397, 49, 317, 164, 851, 803, 205, 216, 49, 342, 215, 49, 393, 243, 205, 216, 196, 177, 144, 133, 155, 263, 39,
  376, 255, 872, 264, 216, 345, 199, 170, 155, 25, 412, 215, 263, 345, 199, 170, 155, 25, 212, 616, 157, 732, 174, 149, 229,
  266, 328, 311, 165, 199, 196, 350, 915, 372, 391, 246, 111, 123, 248, 320, 283, 303, 345, 354, 374, 396, 49, 456, 111, 25,
  272, 172, 149, 164, 774, 327, 228, 913, 854, 195, 215, 203, 28, 393, 243, 203, 28, 456, 111, 124, 203, 195, 215, 25, 315,
  690, 264, 203, 195, 21, 229, 259, 139, 123, 133, 184, 203, 195, 214, 28, 155, 626, 619, 732, 776, 872, 215, 231, 25, 411,
  214, 266, 201, 23, 315, 264, 231, 200, 190, 216, 25, 734, 774, 873, 216, 266, 243, 200, 23, 412, 215, 245, 28, 315, 704,
  111, 264, 203, 23, 243, 263, 203, 23, 273, 774, 264, 216, 25, 314, 872, 215, 28, 411, 214, 28, 161, 634, 731, 719, 839,
  142, 872, 776, 215, 266, 200, 23, 315, 264, 216, 196, 146, 109, 25, 411, 809, 805, 228, 28, 345, 854, 146, 18, 393, 776,
  214, 231, 28, 315, 263, 216, 196, 146, 109, 201, 25, 350, 444, 802, 216, 35, 345, 851, 314, 214, 231, 28, 393, 774, 216,
  196, 146, 112, 243, 36, 314, 214, 231, 28, 378, 228, 809, 776, 215, 203, 25, 315, 264, 203, 195, 21, 349, 327, 345, 307,
  142, 178, 851, 315, 264, 203, 195, 21, 393, 368, 315, 264, 203, 195, 21, 258, 838, 142, 872, 776, 215, 266, 200, 23, 315
]

private def tapeChunk12 : List Nat := [
  264, 216, 196, 146, 109, 25, 412, 774, 215, 266, 200, 23, 315, 802, 215, 28, 345, 851, 349, 372, 453, 244, 109, 147, 18,
  393, 914, 111, 147, 195, 243, 214, 28, 453, 690, 215, 28, 231, 305, 809, 328, 43, 349, 326, 43, 378, 809, 776, 327, 228,
  215, 203, 25, 315, 690, 264, 203, 195, 21, 229, 142, 178, 263, 203, 195, 21, 349, 774, 327, 228, 345, 306, 142, 178, 372,
  46, 315, 690, 264, 203, 195, 21, 229, 142, 178, 263, 203, 195, 21, 272, 774, 873, 216, 196, 149, 243, 200, 231, 28, 412,
  215, 245, 28, 315, 704, 111, 264, 203, 23, 243, 263, 203, 23, 174, 731, 719, 839, 142, 872, 776, 215, 266, 200, 23, 315,
  264, 216, 242, 111, 147, 18, 411, 809, 805, 228, 28, 345, 854, 144, 18, 393, 776, 214, 196, 144, 112, 201, 25, 315, 263,
  216, 231, 201, 25, 350, 444, 802, 216, 35, 345, 851, 147, 18, 393, 774, 216, 266, 228, 178, 201, 25, 314, 214, 196, 144,
  112, 201, 25, 378, 228, 809, 776, 215, 203, 25, 315, 264, 203, 193, 216, 25, 349, 327, 345, 307, 142, 178, 851, 147, 18,
  393, 368, 315, 264, 203, 193, 36, 258, 838, 142, 872, 776, 215, 266, 200, 23, 315, 264, 216, 242, 111, 147, 18, 412, 774,
  215, 266, 200, 23, 315, 802, 215, 28, 345, 851, 147, 18, 393, 914, 111, 243, 214, 28, 453, 690, 215, 28, 231, 305, 809,
  328, 43, 349, 326, 43, 378, 809, 776, 327, 228, 215, 203, 25, 315, 690, 264, 203, 193, 216, 25, 229, 142, 263, 203, 193,
  147, 216, 25, 349, 774, 327, 228, 345, 306, 142, 178, 372, 46, 315, 690, 264, 203, 193, 216, 25, 229, 142, 263, 203, 193,
  147, 216, 25, 270, 776, 872, 215, 231, 25, 411, 214, 196, 149, 201, 25, 315, 264, 231, 200, 190, 196, 149, 216, 25, 165,
  726, 872, 216, 805, 199, 25, 345, 773, 245, 111, 192, 19, 315, 111, 241, 196, 19, 412, 214, 231, 199, 190, 244, 112, 196,
  311, 270, 149, 345, 333, 121, 393, 320, 303, 328, 350, 43, 266, 773, 732, 229, 199, 244, 112, 149, 196, 214, 345, 393, 320,
  303, 396, 453, 370, 329, 40, 272, 243, 199, 228, 216, 196, 171, 161, 327, 345, 851, 149, 303, 323, 350, 411, 374, 257, 139,
  184, 308, 365, 400, 370, 333, 408, 386, 249, 354, 426, 441, 55, 393, 319, 149, 303, 370, 397, 410, 334, 190, 455, 111, 836,
  257, 139, 184, 308, 364, 130, 121, 347, 358, 426, 443, 276, 403, 432, 465, 477, 59, 378, 347, 358, 360, 285, 304, 257, 139,
  184, 282, 387, 403, 426, 61, 314, 112, 731, 161, 174, 243, 199, 196, 214, 23, 270, 229, 199, 25
]

private def mainTape : List Nat := tapeChunk0 ++ tapeChunk1 ++ tapeChunk2 ++ tapeChunk3 ++ tapeChunk4 ++ tapeChunk5 ++ tapeChunk6 ++ tapeChunk7 ++ tapeChunk8 ++ tapeChunk9 ++ tapeChunk10 ++ tapeChunk11 ++ tapeChunk12

private def initS0 : Nat :=
  (adj7Fast 0 <<< 0) ||| (adj7Fast 1 <<< 1) ||| (adj7Fast 2 <<< 2) |||
  (adj7Fast 3 <<< 3) ||| (adj7Fast 4 <<< 4) ||| (adj7Fast 5 <<< 5)

private theorem mainTape_ok : checkTape mainTape [initS0] = true := by decide +kernel

private theorem edgeAdj_sound {u v : PosVert 14850} (h : edgeAdj u.1 v.1 = true) :
    (gapGcdGraph 14850).Adj u v := by
  unfold edgeAdj at h
  rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  refine ⟨fun heq => h.1 (congrArg Subtype.val heq), ?_⟩
  rw [h.2]
  split <;> omega

private theorem testBit_mkAdj7 (uVal : Nat) (L : List Nat) (start k : Nat)
    (h : (mkAdj7 uVal L start).testBit k = true) :
    ∃ j, j < L.length ∧ k = 7 * (start + j) ∧ edgeAdj uVal (L.getD j 0) = true := by
  induction L generalizing start with
  | nil => simp [mkAdj7] at h
  | cons vVal rest ih =>
      unfold mkAdj7 at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · split at h1
        · rename_i hedge
          rw [Nat.testBit_shiftLeft] at h1
          simp only [Nat.testBit_one_eq_true_iff_self_eq_zero, Bool.and_eq_true, decide_eq_true_eq] at h1
          exact ⟨0, by simp, by omega, hedge⟩
        · simp at h1
      · obtain ⟨j, hj, hk, hedge⟩ := ih (start + 1) h2
        exact ⟨j + 1, by simp; omega, by omega, hedge⟩

private def ValidState (f : Fin 66 → Fin 7) (S : Nat) : Prop :=
  ∀ u : Fin 66, S.testBit (7 * u.1 + (f u).1) = false

private theorem validState_or {f : Fin 66 → Fin 7} {S1 S2 : Nat}
    (h1 : ValidState f S1) (h2 : ValidState f S2) : ValidState f (S1 ||| S2) := by
  intro u
  rw [Nat.testBit_or, h1 u, h2 u]
  rfl

private theorem validState_adj7 {f : Fin 66 → Fin 7}
    (hf : ∀ i j : Fin 66, edgeAdj (hVerts.getD i.1 0) (hVerts.getD j.1 0) = true → f i ≠ f j)
    (u : Fin 66) : ValidState f (adj7Fast u.1 <<< (f u).1) := by
  intro v
  by_contra h
  have htrue : (adj7Fast u.1 <<< (f u).1).testBit (7 * v.1 + (f v).1) = true := by
    cases hb : (adj7Fast u.1 <<< (f u).1).testBit (7 * v.1 + (f v).1)
    · exact absurd hb h
    · rfl
  have heq_adj : adj7Fast u.1 = mkAdj7 (hVerts.getD u.1 0) hVerts 0 := by
    have hall := List.all_eq_true.mp adj7Fast_eq_mkAdj7 u.1 (List.mem_range.mpr u.2)
    exact beq_iff_eq.mp hall
  rw [heq_adj, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at htrue
  obtain ⟨j, hj, hkj, hedge⟩ := testBit_mkAdj7 (hVerts.getD u.1 0) hVerts 0 _ htrue.2
  have hfv_lt : (f v).1 < 7 := (f v).2
  have hfu_lt : (f u).1 < 7 := (f u).2
  have hjv : j = v.1 := by omega
  have hf_eq : (f v).1 = (f u).1 := by omega
  rw [hjv] at hedge
  exact hf u v hedge (Fin.ext hf_eq.symm)

private theorem not_dead_of_valid {f : Fin 66 → Fin 7} {S : Nat} (hS : ValidState f S)
    (u : Fin 66) (hdead : ((S >>> (7 * u.1)) &&& 127 == 127) = true) : False := by
  rw [beq_iff_eq] at hdead
  have hbit := congrArg (fun x => x.testBit (f u).1) hdead
  rw [Nat.testBit_and, Nat.testBit_shiftRight] at hbit
  have h127 : (127 : Nat).testBit (f u).1 = true := by
    have hlt := (f u).2
    interval_cases (f u).1 <;> rfl
  rw [hS u, h127] at hbit
  simp at hbit

private theorem unit_forces_color {f : Fin 66 → Fin 7} {S : Nat} (hS : ValidState f S)
    (u : Fin 66) (c : Nat) (_hc : c < 7)
    (hunit : (((S >>> (7 * u.1)) &&& 127) ||| (1 <<< c) == 127) = true) :
    (f u).1 = c := by
  rw [beq_iff_eq] at hunit
  have hbit := congrArg (fun x => x.testBit (f u).1) hunit
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft] at hbit
  have h127 : (127 : Nat).testBit (f u).1 = true := by
    have hlt := (f u).2
    interval_cases (f u).1 <;> rfl
  rw [hS u, h127] at hbit
  simp only [Bool.false_and, Bool.false_or, Nat.testBit_one_eq_true_iff_self_eq_zero,
    Bool.and_eq_true, decide_eq_true_eq] at hbit
  omega

private theorem validState_forbid {f : Fin 66 → Fin 7} {S : Nat} (hS : ValidState f S)
    (u : Fin 66) (c : Nat) (hc : c < 7) (hne : (f u).1 ≠ c) :
    ValidState f (S ||| (1 <<< (7 * u.1 + c))) := by
  apply validState_or hS
  intro v
  rw [Nat.testBit_shiftLeft]
  by_cases hge : 7 * u.1 + c ≤ 7 * v.1 + (f v).1
  · simp only [hge, decide_true, Bool.true_and]
    rw [Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
    have hfv_lt := (f v).2
    intro heq
    have huv : u.1 = v.1 := by omega
    have hfc : (f v).1 = c := by omega
    have hv_eq : v = u := Fin.ext huv.symm
    rw [hv_eq] at hfc
    exact hne hfc
  · simp [hge]

private theorem checkTape_sound {f : Fin 66 → Fin 7}
    (hf : ∀ i j : Fin 66, edgeAdj (hVerts.getD i.1 0) (hVerts.getD j.1 0) = true → f i ≠ f j)
    (tape stack : List Nat) (hchk : checkTape tape stack = true)
    (hex : ∃ S ∈ stack, ValidState f S) : False := by
  induction tape generalizing stack with
  | nil =>
      cases stack with
      | nil => obtain ⟨_, hm, _⟩ := hex; simp at hm
      | cons _ _ => simp [checkTape] at hchk
  | cons op rest ih =>
      cases stack with
      | nil => simp [checkTape] at hchk
      | cons S stack' =>
          unfold checkTape at hchk
          obtain ⟨T, hTmem, hTval⟩ := hex
          have hTcases : S = T ∨ T ∈ stack' := by
            rcases List.mem_cons.mp hTmem with rfl | h
            · exact Or.inl rfl
            · exact Or.inr h
          by_cases h1 : op < 66
          · rw [ite_eq_left h1, Bool.and_eq_true] at hchk
            rcases hTcases with rfl | hTin
            · exact not_dead_of_valid hTval ⟨op, h1⟩ hchk.1
            · exact ih stack' hchk.2 ⟨T, hTin, hTval⟩
          · rw [ite_eq_right h1] at hchk
            by_cases h2 : op < 528
            · rw [ite_eq_left h2, Bool.and_eq_true] at hchk
              let u : Fin 66 := ⟨(op - 66) / 7, by omega⟩
              let c : Nat := (op - 66) % 7
              have hc : c < 7 := Nat.mod_lt _ (by omega)
              rcases hTcases with rfl | hTin
              · have hfc : (f u).1 = c := unit_forces_color hTval u c hc hchk.1
                have hS' : ValidState f (S ||| (adj7Fast u.1 <<< c)) := by
                  rw [← hfc]
                  exact validState_or hTval (validState_adj7 hf u)
                exact ih _ hchk.2 ⟨_, List.mem_cons_self .., hS'⟩
              · exact ih _ hchk.2 ⟨T, List.mem_cons_of_mem _ hTin, hTval⟩
            · rw [ite_eq_right h2] at hchk
              by_cases h3 : op < 990
              · rw [ite_eq_left h3] at hchk
                let u : Fin 66 := ⟨(op - 528) / 7, by omega⟩
                let c : Nat := (op - 528) % 7
                have hc : c < 7 := Nat.mod_lt _ (by omega)
                rcases hTcases with rfl | hTin
                · by_cases hfc : (f u).1 = c
                  · have hS' : ValidState f (S ||| (adj7Fast u.1 <<< c)) := by
                      rw [← hfc]
                      exact validState_or hTval (validState_adj7 hf u)
                    exact ih _ hchk ⟨_, List.mem_cons_self .., hS'⟩
                  · have hS' : ValidState f (S ||| (1 <<< (7 * u.1 + c))) :=
                      validState_forbid hTval u c hc hfc
                    exact ih _ hchk ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hS'⟩
                · exact ih _ hchk ⟨T, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hTin), hTval⟩
              · rw [ite_eq_right h3] at hchk; simp at hchk

private def hPosVert (i : Fin 66) : PosVert 14850 :=
  ⟨hVerts.getD i.1 0, by
    have hi : i.1 < hVerts.length := by rw [hVerts_len]; exact i.2
    have hmem : hVerts.getD i.1 0 ∈ hVerts := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    have hb := List.all_eq_true.mp hVerts_bounds _ hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb⟩

private theorem exists_perm_of_clique6 (c : Fin 6 → Fin 7) (hinj : Function.Injective c) :
    ∃ π : Equiv.Perm (Fin 7), ∀ i : Fin 6, π (c i) = ⟨i.1, by omega⟩ := by
  let S : Finset (Fin 7) := Finset.univ.image c
  have hScard : S.card = 6 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcomp : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hScard]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcomp
  have hr_not : r ∉ S := by
    have : r ∈ Finset.univ \ S := by rw [hr]; exact Finset.mem_singleton_self r
    exact (Finset.mem_sdiff.mp this).2
  let g : Fin 7 → Fin 7 := fun j =>
    if h : j.1 < 6 then c ⟨j.1, h⟩ else r
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp [g] at hab
    split at hab <;> split at hab
    · rename_i ha hb
      have hfin : (⟨a.1, ha⟩ : Fin 6) = ⟨b.1, hb⟩ := hinj hab
      exact Fin.ext (Fin.mk.inj hfin)
    · rename_i ha _
      exact absurd (hab ▸ Finset.mem_image_of_mem c (Finset.mem_univ (⟨a.1, ha⟩ : Fin 6))) hr_not
    · rename_i _ hb
      exact absurd (hab.symm ▸ Finset.mem_image_of_mem c (Finset.mem_univ (⟨b.1, hb⟩ : Fin 6))) hr_not
    · omega
  let e : Equiv.Perm (Fin 7) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨e.symm, fun i => ?_⟩
  apply e.injective
  rw [Equiv.apply_symm_apply]
  change c i = g ⟨i.1, by omega⟩
  simp [g, i.2]

private theorem not_colorable_14850 : ¬ Nonempty ((gapGcdGraph 14850).Coloring (Fin 7)) := by
  rintro ⟨col⟩
  let c0 : Fin 6 → Fin 7 := fun i => col (hPosVert ⟨i.1, by omega⟩)
  have hc0_inj : Function.Injective c0 := by
    intro i j hij
    by_contra hne
    have hij_nat : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    have hall1 := List.all_eq_true.mp cl6_edges_ok i.1 (List.mem_range.mpr i.2)
    have hall2 := List.all_eq_true.mp hall1 j.1 (List.mem_range.mpr j.2)
    have hedge : edgeAdj (hVerts.getD i.1 0) (hVerts.getD j.1 0) = true := by
      simpa [hij_nat] using hall2
    have hadj : (gapGcdGraph 14850).Adj (hPosVert ⟨i.1, by omega⟩) (hPosVert ⟨j.1, by omega⟩) :=
      edgeAdj_sound hedge
    exact col.valid hadj hij
  obtain ⟨π, hπ⟩ := exists_perm_of_clique6 c0 hc0_inj
  let f : Fin 66 → Fin 7 := fun u => π (col (hPosVert u))
  have hf : ∀ i j : Fin 66, edgeAdj (hVerts.getD i.1 0) (hVerts.getD j.1 0) = true → f i ≠ f j := by
    intro i j hedge heq
    have hcol_eq : col (hPosVert i) = col (hPosVert j) := π.injective heq
    exact col.valid (edgeAdj_sound hedge) hcol_eq
  have hf_cl : ∀ i : Fin 6, (f ⟨i.1, by omega⟩).1 = i.1 := fun i =>
    congrArg Fin.val (hπ i)
  have hS0 : ValidState f initS0 := by
    unfold initS0
    have h0 : ValidState f (adj7Fast 0 <<< 0) := by
      have h := validState_adj7 hf ⟨0, by omega⟩
      rwa [hf_cl ⟨0, by omega⟩] at h
    have h1 : ValidState f (adj7Fast 1 <<< 1) := by
      have h := validState_adj7 hf ⟨1, by omega⟩
      rwa [hf_cl ⟨1, by omega⟩] at h
    have h2 : ValidState f (adj7Fast 2 <<< 2) := by
      have h := validState_adj7 hf ⟨2, by omega⟩
      rwa [hf_cl ⟨2, by omega⟩] at h
    have h3 : ValidState f (adj7Fast 3 <<< 3) := by
      have h := validState_adj7 hf ⟨3, by omega⟩
      rwa [hf_cl ⟨3, by omega⟩] at h
    have h4 : ValidState f (adj7Fast 4 <<< 4) := by
      have h := validState_adj7 hf ⟨4, by omega⟩
      rwa [hf_cl ⟨4, by omega⟩] at h
    have h5 : ValidState f (adj7Fast 5 <<< 5) := by
      have h := validState_adj7 hf ⟨5, by omega⟩
      rwa [hf_cl ⟨5, by omega⟩] at h
    exact validState_or (validState_or (validState_or (validState_or (validState_or h0 h1) h2) h3) h4) h5
  exact checkTape_sound hf mainTape [initS0] mainTape_ok ⟨initS0, List.mem_cons_self .., hS0⟩


private theorem hVerts_cl6_ne :
    ∀ i j : Fin 6, i ≠ j → hVerts.getD i.1 0 ≠ hVerts.getD j.1 0 := by
  decide

private theorem clique6_14850 :
    ∃ s : Finset (PosVert 14850), (gapGcdGraph 14850).IsNClique 6 s := by
  let f : Fin 6 → PosVert 14850 := fun i => hPosVert ⟨i.1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hVerts_cl6_ne i j hne (congrArg Subtype.val hij)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hij_nat : i.1 ≠ j.1 := fun h => hxy (congrArg f (Fin.ext h))
    have hall1 := List.all_eq_true.mp cl6_edges_ok i.1 (List.mem_range.mpr i.2)
    have hall2 := List.all_eq_true.mp hall1 j.1 (List.mem_range.mpr j.2)
    have hedge : edgeAdj (hVerts.getD i.1 0) (hVerts.getD j.1 0) = true := by
      simpa [hij_nat] using hall2
    exact edgeAdj_sound hedge
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

end DisproofCore

/-- Supporting witness lemma: `D_14850` contains a `6`-clique (`ω(D_14850) ≥ 6`): `{10080, 10368, 10560, 10584, 10752, 10800}`. -/
theorem clique6_14850 :
    ∃ s : Finset (PosVert 14850), (gapGcdGraph 14850).IsNClique 6 s :=
  DisproofCore.clique6_14850

/-- `D_14850` is `7`-clique-free (`ω(D_14850) ≤ 6`). -/
theorem cliqueFree7_14850 : (gapGcdGraph 14850).CliqueFree 7 :=
  DisproofCore.cliqueFree7_14850

/-- `D_14850` admits no proper `7`-coloring (`χ(D_14850) ≥ 8`). -/
theorem not_colorable_14850 : ¬ Nonempty ((gapGcdGraph 14850).Coloring (Fin 7)) :=
  DisproofCore.not_colorable_14850

/--
**Disproof of `gapGcdGraph_chromatic_le_clique_succ`.**
Counterexample at `n = 14850`, `k = 6`: `D_14850` is `7`-clique-free (`ω(D_14850) ≤ 6`)
yet admits no proper `7`-coloring (`χ(D_14850) ≥ 8`).
-/
theorem not_gapGcdGraph_chromatic_le_clique_succ :
    ¬ (∀ (n k : ℕ), 1 ≤ n → (gapGcdGraph n).CliqueFree (k + 1) →
        Nonempty ((gapGcdGraph n).Coloring (Fin (k + 1)))) := by
  intro h
  exact DisproofCore.not_colorable_14850 (h 14850 6 (by omega) DisproofCore.cliqueFree7_14850)

/-! ## Part 3: Elementary Two-Adic Valuation Coloring Upper Bound (`χ(D_n) ≤ ⌊log_2 n⌋ + 1`) -/

/-- Elementary 2-adic valuation on natural numbers (`v2 0 = 0`). -/
private def v2 (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then v2 (n / 2) + 1
  else 0
termination_by n
decreasing_by omega

private lemma v2_pow_dvd (n : ℕ) : 2 ^ v2 n ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [v2]
    · by_cases h2 : n % 2 = 0
      · rw [v2, dite_eq_right h0, ite_eq_left h2]
        have hd := ih (n / 2) (by omega)
        have heq : 2 * (n / 2) = n := by omega
        rw [Nat.pow_succ']
        have hmul := Nat.mul_dvd_mul_left 2 hd
        rwa [heq] at hmul
      · rw [v2, dite_eq_right h0, ite_eq_right h2]
        simp

private lemma v2_le_log {n : ℕ} (hn : 1 ≤ n) : v2 n ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by omega) (Nat.le_of_dvd (by omega) (v2_pow_dvd n))

private lemma v2_two_mul {n : ℕ} (hn : 0 < n) : v2 (2 * n) = v2 n + 1 := by
  have h1 : 2 * n ≠ 0 := by omega
  have h2 : (2 * n) % 2 = 0 := by omega
  rw [v2, dite_eq_right h1, ite_eq_left h2, Nat.mul_div_right n (by omega)]

private lemma v2_mul_odd {m : ℕ} (hodd : m % 2 = 1) (g : ℕ) : v2 (m * g) = v2 g := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases hg0 : g = 0
    · subst hg0; simp [v2]
    · have hmg0 : m * g ≠ 0 := Nat.mul_ne_zero (by omega) hg0
      by_cases hg2 : g % 2 = 0
      · have hmg2 : (m * g) % 2 = 0 := by
          rw [Nat.mul_mod, hg2]; simp
        have hdiv : (m * g) / 2 = m * (g / 2) := by
          have hge : g = 2 * (g / 2) := by omega
          conv_lhs => rw [hge, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
          exact Nat.mul_div_right _ (by omega)
        rw [v2, dite_eq_right hmg0, ite_eq_left hmg2, hdiv]
        conv_rhs => rw [v2, dite_eq_right hg0, ite_eq_left hg2]
        rw [ih (g / 2) (by omega)]
      · have hmg2 : ¬ (m * g) % 2 = 0 := by
          rw [Nat.mul_mod, hodd]; omega
        rw [v2, dite_eq_right hmg0, ite_eq_right hmg2]
        conv_rhs => rw [v2, dite_eq_right hg0, ite_eq_right hg2]

private lemma v2_le_v2_mul {k : ℕ} (hk : 0 < k) (g : ℕ) : v2 g ≤ v2 (k * g) := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases hg0 : g = 0
    · subst hg0; simp [v2]
    · by_cases hg2 : g % 2 = 0
      · have hkg0 : k * g ≠ 0 := Nat.mul_ne_zero (by omega) hg0
        have hkg2 : (k * g) % 2 = 0 := by
          rw [Nat.mul_mod, hg2]; simp
        have hdiv : (k * g) / 2 = k * (g / 2) := by
          have hge : g = 2 * (g / 2) := by omega
          conv_lhs => rw [hge, ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
          exact Nat.mul_div_right _ (by omega)
        rw [v2, dite_eq_right hg0, ite_eq_left hg2]
        conv_rhs => rw [v2, dite_eq_right hkg0, ite_eq_left hkg2, hdiv]
        have := ih (g / 2) (by omega)
        omega
      · rw [v2, dite_eq_right hg0, ite_eq_right hg2]
        exact Nat.zero_le _

private lemma v2_lt_v2_mul_even {m g : ℕ} (hm : 0 < m) (hg : 0 < g) (heven : m % 2 = 0) :
    v2 g < v2 (m * g) := by
  have hm_eq : m = 2 * (m / 2) := by omega
  have hk : 0 < m / 2 := by omega
  have hkg : 0 < (m / 2) * g := Nat.mul_pos hk hg
  rw [hm_eq, Nat.mul_assoc, v2_two_mul hkg]
  have := v2_le_v2_mul hk g
  omega

/-- Two-adic valuation coloring upper bound: for every `n ≥ 1`, `D_n` admits a proper
`(Nat.log 2 n + 1)`-coloring. -/
theorem gapGcdGraph_colorable_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((gapGcdGraph n).Coloring (Fin (Nat.log 2 n + 1))) := by
  have _ := hn
  have hbound : ∀ u : PosVert n, v2 u.1 < Nat.log 2 n + 1 := by
    intro u
    have h1 : v2 u.1 ≤ Nat.log 2 u.1 := v2_le_log u.2.1
    have h2 : Nat.log 2 u.1 ≤ Nat.log 2 n := Nat.log_mono_right u.2.2
    omega
  refine ⟨SimpleGraph.Coloring.mk (fun u => ⟨v2 u.1, hbound u⟩) ?_⟩
  intro u v huv heq
  have hval : v2 u.1 = v2 v.1 := congrArg Fin.val heq
  have hne_val : u.1 ≠ v.1 := fun h => huv.1 (Subtype.ext h)
  have hpair : ∀ x y : PosVert n, x.1 < y.1 →
      Nat.gcd x.1 y.1 = Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) →
      v2 x.1 ≠ v2 y.1 := by
    intro x y hxy hgcd
    have habs : Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) = y.1 - x.1 := by omega
    have hg_eq : Nat.gcd x.1 y.1 = y.1 - x.1 := hgcd.trans habs
    set g := y.1 - x.1 with hg_def
    have hgpos : 0 < g := by omega
    have hgdvd : g ∣ x.1 := by
      rw [← hg_eq]
      exact Nat.gcd_dvd_left x.1 y.1
    rcases hgdvd with ⟨m, hm⟩
    have hx_eq : x.1 = m * g := by rw [hm, Nat.mul_comm]
    have hy_eq : y.1 = (m + 1) * g := by
      have : y.1 = x.1 + g := by omega
      rw [this, hx_eq, Nat.add_mul, Nat.one_mul]
    have hmpos : 0 < m := by
      have hxpos : 1 ≤ x.1 := x.2.1
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.zero_mul] at hx_eq
      omega
    by_cases hpar : m % 2 = 0
    · have hodd : (m + 1) % 2 = 1 := by omega
      have h1 : v2 g < v2 (m * g) := v2_lt_v2_mul_even hmpos hgpos hpar
      have h2 : v2 ((m + 1) * g) = v2 g := v2_mul_odd hodd g
      rw [hx_eq, hy_eq]
      omega
    · have hodd : m % 2 = 1 := by omega
      have heven : (m + 1) % 2 = 0 := by omega
      have h1 : v2 (m * g) = v2 g := v2_mul_odd hodd g
      have h2 : v2 g < v2 ((m + 1) * g) := v2_lt_v2_mul_even (by omega) hgpos heven
      rw [hx_eq, hy_eq]
      omega
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · exact hpair u v hlt huv.2 hval
  · exact hpair v u hgt huv.symm.2 hval.symm

/-- Particular case at `n = 14850`: `D_14850` admits a proper `14`-coloring (`χ(D_14850) ≤ 14`). -/
theorem gapGcdGraph_colorable_14_14850 :
    Nonempty ((gapGcdGraph 14850).Coloring (Fin 14)) := by
  have hlog : Nat.log 2 14850 = 13 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by decide : 2 ^ 13 ≤ 14850) (by decide : 14850 < 2 ^ 14)
  simpa [hlog] using gapGcdGraph_colorable_log_add_one 14850 (by omega)

end GapGcdGraph

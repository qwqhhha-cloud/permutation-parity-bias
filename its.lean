import Std
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.Perm.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/- Lean 4.19.0, mathlib v4.19.0. The source is a single file.
   See family_spec, sharp_cutoff, bias, same_limit, marked_rec, point_mass_bound.
   Two separate analytic checks close the file. No claim of a full CLT. -/

/- Endpoints -/
/- The three patterns are specified by strict inequalities, with no
   recurrence or counting assumption. Every admissible permutation is an
   instance of the more general statement for lists of natural numbers. -/
namespace Class10

def legal : List Nat → Prop
  | x :: y :: z :: xs =>
      ((y < x ∧ x < z) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x)) ∧ legal (y :: z :: xs)
  | _ => True

def firstUp : List Nat → Nat
  | x :: y :: _ => if x < y then 1 else 0
  | _ => 0

def lastUp : List Nat → Nat
  | _ :: y :: z :: xs => lastUp (y :: z :: xs)
  | xs => firstUp xs

def asc : List Nat → Nat
  | x :: y :: xs => firstUp (x :: y :: xs) + asc (y :: xs)
  | _ => 0

def triples : List Nat → Nat
  | x :: y :: z :: xs => (if z < y ∧ y < x then 1 else 0) + triples (y :: z :: xs)
  | _ => 0

theorem flags (a b : Nat) (xs : List Nat) :
    firstUp (a::b::xs) ≤ 1 ∧ lastUp (a::b::xs) ≤ 1 := by
  induction xs generalizing a b with
  | nil => simp [firstUp, lastUp]; split <;> decide
  | cons c xs ih =>
    rw [lastUp]
    exact ⟨by simp [firstUp]; split <;> decide, (ih b c).2⟩

/-- Identity (12) written without truncated subtraction, including length two. -/
theorem identity (a b : Nat) (xs : List Nat) (h : legal (a::b::xs)) :
    triples (a::b::xs) + 2 + 2 * asc (a::b::xs) =
    (a::b::xs).length + firstUp (a::b::xs) + lastUp (a::b::xs) := by
  induction xs generalizing a b with
  | nil => simp [triples,asc,lastUp]; omega
  | cons c xs ih =>
    rw [legal] at h
    have ih' := ih b c h.2
    have loc : (if c < b ∧ b < a then 1 else 0) + firstUp (a::b::c::xs) +
        firstUp (b::c::xs) = 1 := by
      simp only [firstUp]
      have := h.1
      split <;> split <;> split <;> omega
    rw [triples, asc, lastUp, List.length_cons]
    omega

theorem parity_iff (a b : Nat) (xs : List Nat) (h : legal (a::b::xs)) :
    triples (a::b::xs) % 2 = (a::b::xs).length % 2 ↔
      firstUp (a::b::xs) = lastUp (a::b::xs) := by
  have := identity a b xs h
  obtain ⟨f,l⟩ := flags a b xs
  omega

/-- A descending last step forces the minimum into the final position. -/
theorem last_min (a b : Nat) (xs : List Nat) (h : legal (a::b::xs))
    (ne : a ≠ b) (hd : lastUp (a::b::xs) = 0) :
    ∀ y ∈ (a::b::xs).dropLast, (a::b::xs).getLastD 0 < y := by
  induction xs generalizing a b with
  | nil =>
    simp [lastUp,firstUp] at hd
    intro y hy; have eq : y = a := by simpa using hy
    change b < y; omega
  | cons c xs ih =>
    rw [legal] at h
    rw [lastUp] at hd
    have hc := h.1
    specialize ih b c h.2 (by omega) hd
    have hmin := ih b (by simp)
    have hmin' : (b::c::xs).getLastD 0 ≤ c := by
      cases xs with
      | nil => exact Nat.le_refl _
      | cons d ds => exact Nat.le_of_lt (ih c (by simp))
    have hlt : (b::c::xs).getLastD 0 < a := by omega
    have e : (a::b::c::xs).getLastD 0 = (b::c::xs).getLastD 0 := rfl
    rw [e]
    intro y hy
    change y ∈ a :: (b::c::xs).dropLast at hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hlt
    · exact ih y hy'

#print axioms identity
#print axioms parity_iff
#print axioms last_min
end Class10

/- Seeds -/
/- Exact finite computations, performed by reduction in the Lean kernel. -/
namespace Class10
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def scale : Nat := 10^22
def lower : Nat := 3587965095278357876610
def upper : Nat := 3587965095278357876690
def budget : Nat := 10^137

def bonus (n : Nat) : Nat := if n % 2 = 0 then 1 else 0

def coeff (m i : Nat) : Nat :=
  (m-i).factorial / (i.factorial * (m-i-i).factorial)

def accum (m : Nat) (xs : List (Nat × Nat)) : Nat → Nat × Nat
  | 0 => (bonus (m+1), bonus (m+1))
  | i+1 =>
    let z := accum m xs i
    let y := xs.getD (2*i) (0,0)
    let k := coeff m i
    (z.1 + k*y.1, z.2 + k*y.2)

def rows : Nat → List (Nat × Nat)
  | 0 => [(1,0)]
  | m+1 =>
    let xs := rows m
    accum m xs (m / 2 + 1) :: xs

def verify (i : Nat) (z : Nat × Nat) : Bool :=
  let a := z.1
  let b := z.2
  decide (lower * a ≤ scale * b + budget) &&
  decide (scale * b ≤ upper * a + budget) &&
  (decide (i < 173) ||
    (decide (lower * a ≤ scale * b) && decide (scale * b ≤ upper * a))) &&
  (decide (i < 253) ||
    (decide (lower * a + budget * 2^i ≤ scale * b) &&
     decide (scale * b + budget * 2^i ≤ upper * a)))

def scan : Nat → List (Nat × Nat) → Bool
  | 0, z :: _ => verify 0 z
  | n+1, z :: xs => verify (n+1) z && scan n xs
  | _, [] => false

/-- Input indices i and i+1. The last two checks rearrange the identity
    matching(i+1) + 2*starts(i) = starts(i+1) + total(i). -/
def adj (i : Nat) (x y : Nat × Nat) : Bool :=
  decide (7 * x.1 ≤ y.1 + budget) &&
  (decide (i < 173) || decide (7 * x.1 ≤ y.1)) &&
  (decide (i < 253) || decide (7 * x.1 + budget * 2^i ≤ y.1)) &&
  (decide (i < 92) || decide (5 * (y.2 + x.1) < 2*y.1 + 10*x.2)) &&
  (decide (i ≠ 91) || decide (2*y.1 + 10*x.2 < 5 * (y.2 + x.1)))

def scanPairs : Nat → List (Nat × Nat) → Bool
  | 0, y :: x :: _ => adj 0 x y
  | i+1, y :: x :: xs => adj (i+1) x y && scanPairs i (x::xs)
  | _, _ => false

set_option maxHeartbeats 0 in
theorem checkedBoth :
    scan 255 (rows 255) = true ∧ scanPairs 255 (rows 256) = true := by decide +kernel

theorem checked : scan 255 (rows 255) = true := checkedBoth.1
#print axioms checkedBoth
end Class10

/- Bounds -/
namespace Class10
open Finset
set_option maxHeartbeats 2000000

/-- At length m+1, the prefix has length m - 2*i. -/
def S (a : Nat → Nat) (m : Nat) : Nat :=
  ∑ i ∈ range (m / 2 + 1), (m-i).choose i * a (m-2*i)

def Rec (a : Nat → Nat) : Prop :=
  ∀ m, a (m+1) = bonus (m+1) + S a m

theorem accum_spec (A B : Nat → Nat) (m : Nat) (xs : List (Nat × Nat))
    (hz : ∀ j ≤ m, xs.getD j (0,0) = (A (m-j), B (m-j)))
    (k : Nat) (hk : k ≤ m/2+1) :
    accum m xs k =
      (bonus (m+1) + ∑ i ∈ range k, (m-i).choose i * A (m-2*i),
       bonus (m+1) + ∑ i ∈ range k, (m-i).choose i * B (m-2*i)) := by
  induction k with
  | zero => simp [accum]
  | succ i ih =>
    have hp : i ≤ m-i := by omega
    simp only [accum, ih (by omega), hz (2*i) (by omega), coeff,
      ← Nat.choose_eq_factorial_div_factorial hp, sum_range_succ, Nat.add_assoc]

theorem rows_spec {A B : Nat → Nat} (ha : A 0 = 1) (hb : B 0 = 0)
    (ra : Rec A) (rb : Rec B) (n : Nat) :
    ∀ j ≤ n, (rows n).getD j (0,0) = (A (n-j), B (n-j)) := by
  induction n with
  | zero =>
    intro j h
    have : j = 0 := by omega
    simp [this, rows, ha, hb]
  | succ n ih =>
    intro j hj
    cases j with
    | zero =>
      rw [rows, List.getD_cons_zero, Nat.sub_zero, ra n, rb n]
      exact accum_spec A B n _ ih _ (Nat.le_refl _)
    | succ j =>
      rw [rows, List.getD_cons_succ, Nat.succ_sub_succ]
      exact ih j (by omega)

theorem scan_spec (n : Nat) (xs : List (Nat × Nat)) (h : scan n xs = true) :
    ∀ j ≤ n, verify (n-j) (xs.getD j (0,0)) = true := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [scan] at h
    | cons z zs =>
      intro j hj
      have : j = 0 := by omega
      simpa [scan,this] using h
  | succ n ih =>
    cases xs with
    | nil => simp [scan] at h
    | cons z zs =>
      simp only [scan, Bool.and_eq_true] at h
      intro j hj
      cases j with
      | zero => simpa using h.1
      | succ j =>
        rw [List.getD_cons_succ, Nat.succ_sub_succ]
        exact ih zs h.2 j (by omega)

theorem seed_spec {A B : Nat → Nat} (ha : A 0 = 1) (hb : B 0 = 0)
    (ra : Rec A) (rb : Rec B) (n : Nat) (hn : n ≤ 255) :
    verify n (A n, B n) = true := by
  have h := scan_spec 255 (rows 255) checked (255-n) (by omega)
  rw [rows_spec ha hb ra rb 255 (255-n) (by omega), show 255-(255-n)=n by omega] at h
  exact h

theorem weight_budget (m : Nat) :
    (∑ i ∈ range (m/2+1), (m-i).choose i * budget) ≤ 2^m * budget := by
  rw [← sum_mul]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ ∑ i ∈ range (m/2+1), m.choose i :=
       sum_le_sum fun i _ => Nat.choose_le_choose i (by omega)
    _ ≤ ∑ i ∈ range (m+1), m.choose i :=
       sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)
    _ = _ := Nat.sum_range_choose m

theorem scale_S (A : Nat → Nat) (c m : Nat) :
    S (fun i => c * A i) m = c * S A m := by
  simp only [S, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem bonus_le (n : Nat) : bonus n ≤ 1 := by
  unfold bonus
  split <;> omega

theorem absorb (m : Nat) (hm : 255 ≤ m) :
    budget + 2^m * budget + budget * 2^(m+1) ≤
    (m-1).choose 1 * (budget * 2^(m-2)) := by
  rw [Nat.choose_one_right]
  have p : 1 ≤ (2:Nat)^(m-2) := Nat.one_le_pow _ _ (by decide)
  have h := Nat.mul_le_mul_left budget p
  rw [Nat.mul_one] at h
  have hm2 : (2:Nat)^m = 4 * 2^(m-2) := by
    rw [show m = 2 + (m-2) by omega] at *
    simp [pow_add]
  rw [pow_succ, hm2]
  calc
    _ ≤ 16 * (budget * 2^(m-2)) := by linarith
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- Exponential slack at index m-2 pays for all the possibly bad small prefixes. -/
theorem propagate {A B : Nat → Nat} (ra : Rec A) (rb : ∀ i, S B i ≤ B (i+1))
    (c d : Nat) (hc : c ≤ budget) (m : Nat) (hm : 255 ≤ m)
    (hs : ∀ i ≤ m, c * A i ≤ d * B i + budget)
    (hb : c * A (m-2) + budget * 2^(m-2) ≤ d * B (m-2)) :
    c * A (m+1) + budget * 2^(m+1) ≤ d * B (m+1) := by
  let w := fun i : Nat => (m-i).choose i
  let R := range (m/2+1)
  let f := fun i : Nat => if i = 1 then w 1 * (budget * 2^(m-2)) else 0
  have hp : ∀ i ∈ R, w i * (c * A (m-2*i)) + f i ≤
      w i * (d * B (m-2*i)) + w i * budget := by
    intro i _
    by_cases hi : i = 1
    · subst i
      simp only [f, if_true, Nat.mul_one, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · simp only [f, if_neg hi, Nat.add_zero, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (hs _ (by omega))
  have hf : ∑ i ∈ R, f i = w 1 * (budget * 2^(m-2)) := by
    simp [f, R, show 1 < m/2+1 by omega]
  have ht := sum_le_sum hp
  rw [sum_add_distrib, sum_add_distrib, hf] at ht
  change S (fun i => c * A i) m + _ ≤ S (fun i => d * B i) m + _ at ht
  rw [scale_S,scale_S] at ht
  have hw := weight_budget m
  have ha := absorb m hm
  have he : c * bonus (m+1) ≤ budget :=
    (Nat.mul_le_mul_left c (bonus_le _)).trans (by simpa using hc)
  change c * S A m + (m-1).choose 1 * (budget * 2^(m-2)) ≤
    d * S B m + ∑ i ∈ range (m/2+1), (m-i).choose i * budget at ht
  have hl := Nat.mul_le_mul_left d (rb m)
  rw [ra m,Nat.mul_add]
  omega

theorem general_bound {A B : Nat → Nat} (ra : Rec A) (rb : ∀ i, S B i ≤ B (i+1))
    (c d : Nat) (hc : c ≤ budget)
    (seed : ∀ i ≤ 255, c * A i ≤ d * B i + budget ∧
      (173 ≤ i → c * A i ≤ d * B i) ∧
      (253 ≤ i → c * A i + budget * 2^i ≤ d * B i)) :
    ∀ n, c * A n ≤ d * B n + budget ∧
      (173 ≤ n → c * A n ≤ d * B n) ∧
      (253 ≤ n → c * A n + budget * 2^n ≤ d * B n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 255
    · exact seed n small
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have h := propagate ra rb c d hc m (by omega)
      (fun i hi => (ih i (by omega)).1)
      ((ih (m-2) (by omega)).2.2 (by omega))
    rw [Nat.succ_eq_add_one]
    exact ⟨by omega, fun _ => by omega, fun _ => h⟩

/-- A uniform theorem for all lengths, conditional only on the two recurrences
    and initial counts. Strictly tighter than the manuscript's 20 digits. -/
theorem all_lengths {A B : Nat → Nat} (ha : A 0 = 1) (hb : B 0 = 0)
    (ra : Rec A) (rb : Rec B) (n : Nat) (hn : 173 ≤ n) :
    lower * A n ≤ scale * B n ∧ scale * B n ≤ upper * A n := by
  have base := seed_spec ha hb ra rb
  constructor
  · apply (general_bound (B:=B) ra (fun i => by rw [rb i]; omega) lower scale (by decide +kernel) ?_ n).2.1 hn
    intro i hi
    have h := base i hi
    simp only [verify, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, fun h' => (h.1.2.resolve_left (by omega)).1,
                     fun h' => (h.2.resolve_left (by omega)).1⟩
  · apply (general_bound (B:=A) rb (fun i => by rw [ra i]; omega) scale upper (by decide +kernel) ?_ n).2.1 hn
    intro i hi
    have h := base i hi
    simp only [verify, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.2, fun h' => (h.1.2.resolve_left (by omega)).2,
                     fun h' => (h.2.resolve_left (by omega)).2⟩

#print axioms all_lengths
end Class10

/- Words -/
/- The internal word for π is (n-π_n, ..., n-π_1). In these coordinates
   the allowed triples are 132, 312, 321. A first ascent of π becomes a
   last ascent here. A final descent of π prepends a maximum. -/
namespace Class10
open Finset
set_option maxHeartbeats 1000000

def good : List Nat → Prop
  | x :: y :: z :: xs =>
      ((x < z ∧ z < y) ∨ (y < z ∧ z < x) ∨ (z < y ∧ y < x)) ∧ good (y::z::xs)
  | _ => True

def perm (n : Nat) (v : List Nat) : Prop :=
  v.Nodup ∧ ∀ k, k ∈ v ↔ k < n

theorem perm_iff {v : List Nat} {n : Nat} :
    perm n v ↔ v.Perm (List.range n) := by
  constructor
  · rintro ⟨hd,h⟩
    exact (List.perm_ext_iff_of_nodup hd List.nodup_range).mpr fun k => by
      simpa only [List.mem_range] using h k
  · intro h
    exact ⟨h.nodup_iff.mpr List.nodup_range, fun k => h.mem_iff.trans List.mem_range⟩

theorem perm_len {v : List Nat} {n : Nat} (h : perm n v) : v.length = n := by
  simpa using (perm_iff.mp h).length_eq

theorem peel {v : List Nat} {n : Nat} : perm (n+1) (n::v) ↔ perm n v := by
  simp only [perm,List.nodup_cons,List.mem_cons]
  constructor
  · rintro ⟨⟨h,h'⟩,hv⟩
    refine ⟨h',fun k => ?_⟩
    specialize hv k
    by_cases e : k = n
    · subst k; simp [h]
    · rw [or_iff_right e] at hv
      exact hv.trans (by omega)
  · rintro ⟨h,h'⟩
    refine ⟨⟨by simp [h'],h⟩, fun k => ?_⟩
    rw [h']; omega

theorem top_good {v : List Nat} {n : Nat} (p : perm n v) :
    good (n::v) ↔ good v := by
  match v with
  | [] | [_] => simp [good]
  | x :: y :: xs =>
    have hx := (p.2 x).mp (by simp)
    have hy := (p.2 y).mp (by simp)
    have hxy : x ≠ y := by
      have h := p.1
      simp only [List.nodup_cons,List.mem_cons] at h
      exact fun he => h.1 (.inl he)
    rw [good]
    exact and_iff_right (by omega)

def bump (z t : Nat) := if t < z then t else t+1
def down (z t : Nat) := if t < z then t else t-1

theorem unbump (z t : Nat) : down z (bump z t) = t := by
  simp only [down,bump]; split_ifs <;> omega
theorem rebump {z t : Nat} (h : t ≠ z) : bump z (down z t) = t := by
  simp only [down,bump]; split_ifs <;> omega
theorem bump_inj (z : Nat) : Function.Injective (bump z) :=
  Function.LeftInverse.injective (unbump z)
theorem bump_ne (z t : Nat) : bump z t ≠ z := by
  unfold bump; split <;> omega
theorem bump_lt (z a b : Nat) : bump z a < bump z b ↔ a < b := by
  simp only [bump]; split_ifs <;> omega

theorem map_good (z : Nat) (v : List Nat) :
    good (v.map (bump z)) ↔ good v := by
  match v with
  | [] | [_] | [_,_] => simp [good]
  | x::y::u::xs =>
    simp only [List.map_cons]
    rw [good]
    conv_rhs => rw [good]
    simp only [bump_lt]
    exact and_congr_right' (map_good z (y::u::xs))
termination_by v.length

theorem insert_at {z n : Nat} (hz : z ≤ n) (v : List Nat) :
    perm (n+1) (z :: v.map (bump z)) ↔ perm n v := by
  have nz : z ∉ v.map (bump z) := by
    simp only [List.mem_map]; rintro ⟨a,_,h⟩; exact bump_ne z a h
  simp only [perm,List.nodup_cons,not_false_eq_true,nz,true_and,
    List.nodup_map_iff (bump_inj z), List.mem_cons,List.mem_map]
  apply and_congr_right'
  constructor
  · intro h t
    specialize h (bump z t)
    rw [or_iff_right (bump_ne z t)] at h
    simp only [(bump_inj z).eq_iff,exists_eq_right] at h
    rw [h]; unfold bump; split <;> omega
  · intro h k
    constructor
    · rintro (rfl|⟨t,ht,rfl⟩)
      · omega
      · rw [h] at ht; unfold bump; split <;> omega
    · intro hk
      by_cases e : k = z
      · exact .inl e
      · exact .inr ⟨down z k, (h _).mpr (by unfold down; split <;> omega),rebump e⟩

def pair (n z : Nat) (v : List Nat) : List Nat :=
  z :: (n+1) :: v.map (bump z)

theorem pair_perm {z n : Nat} (hz : z ≤ n) (v : List Nat) :
    perm (n+2) (pair n z v) ↔ perm n v := by
  have sw := List.Perm.swap (n+1) z (v.map (bump z))
  have h : perm (n+2) (pair n z v) ↔ perm (n+2) ((n+1)::z::v.map (bump z)) := by
    rw [perm_iff,perm_iff]
    exact ⟨sw.symm.trans, sw.trans⟩
  rw [h,peel,insert_at hz]

theorem pair_good {z n : Nat} (hz : z ≤ n) {v : List Nat} (hv : perm n v) :
    good (pair n z v) ↔ z ≤ v.headD 0 ∧ good v := by
  have h := (insert_at hz v).mpr hv
  have hp : ∀ x ∈ v.map (bump z), x < n+1 := fun x hx =>
    (h.2 x).mp (List.mem_cons_of_mem _ hx)
  have hd := (List.nodup_cons.mp h.1).2
  have e : good ((n+1) :: v.map (bump z)) ↔ good (v.map (bump z)) := by
    cases v with
    | nil => simp [good]
    | cons x xs =>
      cases xs with
      | nil => simp [good]
      | cons y ys =>
        have hx := hp (bump z x) (by simp)
        have hy := hp (bump z y) (by simp)
        have hn : bump z x ≠ bump z y := by
          simp only [List.map_cons,List.nodup_cons,List.mem_cons] at hd
          exact fun hxy => hd.1 (.inl hxy)
        simp only [List.map_cons]
        rw [good]; exact and_iff_right (by omega)
  rw [map_good] at e
  cases v with
  | nil =>
    have := perm_len hv
    simp at this
    simp [pair,good]; omega
  | cons x xs =>
    have hx := hp (bump z x) (by simp)
    simp only [pair,List.map_cons,List.headD_cons]
    rw [good]
    simp only [List.map_cons] at e
    rw [e]
    apply and_congr_left'
    by_cases h0 : x < z <;> simp [bump, h0] at hx ⊢ <;> omega

theorem max_front {a b : Nat} {xs : List Nat} (h : good (a::b::xs)) :
    ∀ t ∈ xs, t < max a b := by
  induction xs generalizing a b with
  | nil => simp
  | cons c xs ih =>
    rw [good] at h
    have hc := h.1
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hv
    · omega
    · have := ih h.2 t hv; omega

abbrev Code := Sigma (fun _ : List Nat => Nat)
def pairs (s : Finset (List Nat)) : Finset Code :=
  s.sigma fun v => range (v.headD 0 + 1)

def build (n : Nat) (w : Code) := pair n w.2 w.1

def W : Nat → Finset (List Nat)
  | 0 => {[]}
  | 1 => {[0]}
  | n+2 => (W (n+1)).image (List.cons (n+1)) ∪ (pairs (W n)).image (build n)

theorem pairmem {v : List Nat} {z : Nat} {s : Finset (List Nat)} :
    (⟨v,z⟩ : Code) ∈ pairs s ↔ v ∈ s ∧ z ≤ v.headD 0 := by
  simp [pairs, Nat.lt_succ_iff]

theorem head_le {v : List Nat} {n : Nat} (hp : perm n v) : v.headD 0 ≤ n := by
  cases v with
  | nil => simp
  | cons a v => exact Nat.le_of_lt ((hp.2 a).mp (by simp))

theorem max_cases {v : List Nat} {n : Nat} (hp : perm (n+2) v) (hg : good v) :
    (∃ w, v = (n+1)::w) ∨ (∃ z xs, z ≤ n ∧ v = z::(n+1)::xs) := by
  have len := perm_len hp
  cases v with
  | nil => simp at len
  | cons a v =>
    cases v with
    | nil => simp at len
    | cons b xs =>
      have ha := (hp.2 a).mp (by simp)
      have hb := (hp.2 b).mp (by simp)
      have hm := (hp.2 (n+1)).mpr (by omega)
      by_cases e : a = n+1
      · exact .inl ⟨b::xs, by rw [e]⟩
      · have eb : b = n+1 := by
          simp only [List.mem_cons] at hm
          have he : n+1 ∉ xs := fun h => by
            have := max_front hg _ h; omega
          rcases hm with ha | hb | hh
          · omega
          · exact hb.symm
          · exact (he hh).elim
        exact .inr ⟨a,xs,by omega, by rw [eb]⟩

theorem mem_W (n : Nat) (v : List Nat) :
    v ∈ W n ↔ perm n v ∧ good v := by
  match n with
  | 0 =>
    rw [W,mem_singleton]
    exact ⟨fun h => by subst v; simp [perm,good],fun h => List.length_eq_zero_iff.mp (perm_len h.1)⟩
  | 1 =>
    rw [W,mem_singleton]
    constructor
    · rintro rfl; simp [perm,good,Nat.lt_one_iff]
    · rintro ⟨hp,_⟩
      have h := perm_iff.mp hp
      change v.Perm [0] at h
      simpa using h
  | n+2 =>
    rw [W,mem_union,mem_image,mem_image]
    constructor
    · rintro (⟨w,hw,rfl⟩ | ⟨⟨w,z⟩,hw,rfl⟩)
      · obtain ⟨hp,hg⟩ := (mem_W (n+1) w).mp hw
        exact ⟨peel.mpr hp,(top_good hp).mpr hg⟩
      · obtain ⟨hmem,hz⟩ := pairmem.mp hw
        obtain ⟨hp,hg⟩ := (mem_W n w).mp hmem
        have hle := hz.trans (head_le hp)
        exact ⟨(pair_perm hle w).mpr hp,(pair_good hle hp).mpr ⟨hz,hg⟩⟩
    · rintro ⟨hp,hg⟩
      rcases max_cases hp hg with ⟨w,rfl⟩ | ⟨z,xs,hz,rfl⟩
      · have h := peel.mp hp
        exact .inl ⟨w,(mem_W (n+1) w).mpr ⟨h,(top_good h).mp hg⟩, rfl⟩
      · have hz' : z ∉ xs := fun h =>
          (List.nodup_cons.mp hp.1).1 (List.mem_cons_of_mem _ h)
        let w := xs.map (down z)
        have eq : w.map (bump z) = xs := by
          unfold w
          rw [List.map_map]
          have hmap : xs.map (bump z ∘ down z) = xs.map id := by
            apply List.map_inj_left.mpr
            intro a ha
            exact rebump (fun e => hz' (e ▸ ha))
          exact hmap.trans (List.map_id _)
        have pe : pair n z w = z :: (n+1) :: xs := by simp [pair,eq]
        rw [← pe] at hp hg
        have h := (pair_perm hz w).mp hp
        have gg := (pair_good hz h).mp hg
        exact .inr ⟨⟨w,z⟩,pairmem.mpr ⟨(mem_W n w).mpr ⟨h,gg.2⟩,gg.1⟩,pe⟩

theorem build_inj (n : Nat) : Function.Injective (build n) := by
  rintro ⟨v,z⟩ ⟨w,t⟩ h
  simp only [build,pair,List.cons.injEq] at h
  rcases h with ⟨rfl,_,he⟩
  have h' := congrArg (List.map (down z)) he
  simp only [List.map_map,show down z ∘ bump z = id from funext (unbump z),
    List.map_id] at h'
  rw [h']

theorem split_sum (f : List Nat → Nat) (n : Nat) :
    ∑ v ∈ W (n+2), f v =
    (∑ v ∈ W (n+1), f ((n+1)::v)) +
    ∑ v ∈ W n, ∑ z ∈ range (v.headD 0 + 1), f (pair n z v) := by
  have hd : Disjoint ((W (n+1)).image (List.cons (n+1))) ((pairs (W n)).image (build n)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨w,z⟩,hw,he⟩ := mem_image.mp hy
    obtain ⟨hmem,hz⟩ := pairmem.mp hw
    have hh := head_le ((mem_W n w).mp hmem).1
    simp only [build,pair,List.cons.injEq] at he
    omega
  rw [W,sum_union hd,sum_image (by intro a _ b _ e; exact (List.cons.inj e).2),
    sum_image (by intro a _ b _ e; exact build_inj n e)]
  simp only [pairs,sum_sigma,build]

#print axioms mem_W
#print axioms split_sum
end Class10

/- Counting -/
namespace Class10
open Finset
set_option maxHeartbeats 1000000

def mark (b : Bool) (v : List Nat) : Nat := if b then lastUp v else 1
def count (b : Bool) (n : Nat) := ∑ v ∈ W n, mark b v

def F (b : Bool) (n r : Nat) :=
  if n = 0 then 1 else
  ∑ v ∈ W n, (v.headD 0 + r).choose r * mark b v

theorem last_bump (z : Nat) (v : List Nat) :
    lastUp (v.map (bump z)) = lastUp v := by
  match v with
  | [] | [_] | [_,_] => simp [lastUp, firstUp, bump_lt]
  | x :: y :: t :: xs =>
    simp only [List.map_cons,lastUp]
    exact last_bump z (y::t::xs)
termination_by v.length

theorem last_top {m : Nat} {v : List Nat} (h : ∀ x ∈ v, x < m) :
    lastUp (m::v) = lastUp v := by
  match v with
  | [] => rfl
  | [x] =>
    have hx := h x (by simp)
    simp [lastUp,firstUp, show ¬ m < x by omega]
  | _::_::_ => rfl

theorem mark_top (b : Bool) {n : Nat} {v : List Nat} (hv : v ∈ W n) :
    mark b (n::v) = mark b v := by
  have hp := ((mem_W _ _).mp hv).1
  simp only [mark,last_top (m := n) (v := v) (fun x hx => (hp.2 x).mp hx)]

theorem mark_pair (b : Bool) {n z : Nat} {v : List Nat} (hv : v ∈ W n)
    (hz : z ≤ v.headD 0) :
    mark b (pair n z v) = if n = 0 then 1 else mark b v := by
  have hp := ((mem_W _ _).mp hv).1
  have len := perm_len hp
  cases v with
  | nil =>
    simp at len
    simp [pair,mark,lastUp,firstUp,← len, show z = 0 by simpa using hz]
  | cons x xs =>
    have hpos : n ≠ 0 := by simp at len; omega
    have hi := (insert_at (hz.trans (head_le hp)) _).mpr hp
    have h₁ : lastUp (pair n z (x::xs)) = lastUp ((n+1)::(x::xs).map (bump z)) := rfl
    have h₂ := last_top (m := n+1) (v := (x::xs).map (bump z))
      (fun t ht => (hi.2 t).mp (List.mem_cons_of_mem _ ht))
    simp only [mark,h₁,h₂,last_bump,if_neg hpos]

theorem F_step (b : Bool) (m r : Nat) :
    F b (m+2) r = (m+1+r).choose r * count b (m+1) + F b m (r+1) := by
  unfold F
  rw [if_neg (show m+2 ≠ 0 by omega),split_sum, count, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro v hv
    simp only [List.headD_cons,mark_top b hv]
  · have eq : ∀ v ∈ W m, (∑ z ∈ range (v.headD 0 + 1),
        ((pair m z v).headD 0 + r).choose r * mark b (pair m z v)) =
        (v.headD 0 + r + 1).choose (r+1) * (if m = 0 then 1 else mark b v) := by
      intro v hv
      rw [← Nat.sum_range_add_choose, sum_mul]
      apply sum_congr rfl
      intro z hz
      rw [mark_pair b hv (by simpa [Nat.lt_succ_iff] using hz)]
      rfl
    rw [sum_congr rfl eq]
    by_cases h : m = 0
    · subst m
      simp [W]
    · simp only [if_neg h,add_assoc]

theorem F_formula (b : Bool) (m r : Nat) :
    F b (m+1) r = bonus (m+1) +
      ∑ i ∈ range (m/2+1), (m-i+r).choose (r+i) * count b (m-2*i) := by
  match m with
  | 0 =>
    cases b <;> simp [F,W,bonus,count,mark,lastUp,firstUp]
  | 1 =>
    rw [F_step]
    simp [F,bonus]; omega
  | k+2 =>
    rw [show k+2+1 = k+1+2 by omega,F_step,F_formula b k (r+1),
        show (k+2)/2 = k/2+1 by omega]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, mul_zero, Nat.add_zero]
    have hbonus : bonus (k+1) = bonus (k+1+2) := by
      unfold bonus; split <;> split <;> omega
    have eq' : ∀ i ∈ range (k/2+1),
        (k+2-(i+1)+r).choose (r+(i+1)) * count b (k+2-2*(i+1)) =
        (k-i+(r+1)).choose (r+1+i) * count b (k-2*i) := by
      intro i hi; rw [mem_range] at hi; congr 2 <;> omega
    rw [sum_congr rfl eq',hbonus,show k+1+1 = k+2 by omega]; omega

theorem count_rec (b : Bool) : Rec (count b) := by
  intro m
  have h := F_formula b m 0
  simpa [F,S,count] using h

theorem count_sandwich (n : Nat) (hn : 173 ≤ n) :
    lower * count false n ≤ scale * count true n ∧
    scale * count true n ≤ upper * count false n := by
  exact all_lengths (by simp [count,W,mark]) (by simp [count,W,mark,lastUp,firstUp])
    (count_rec false) (count_rec true) n hn

#print axioms count_rec
#print axioms count_sandwich
end Class10

/- Permutations -/
namespace Class10
open Finset
set_option maxHeartbeats 1500000

def flip (n x : Nat) := n - 1 - x
def rc (n : Nat) (v : List Nat) := (v.map (flip n)).reverse

theorem flip_flip {n x : Nat} (hx : x < n) : flip n (flip n x) = x := by
  unfold flip; omega

theorem rc_rc {n : Nat} {v : List Nat} (hp : perm n v) :
    rc n (rc n v) = v := by
  simp only [rc,List.map_reverse,List.reverse_reverse,List.map_map]
  exact (List.map_congr_left (g := id) (fun x hx => flip_flip ((hp.2 x).mp hx))).trans
    (List.map_id _)

theorem rc_perm {n : Nat} {v : List Nat} (hp : perm n v) : perm n (rc n v) := by
  have h := rc_rc hp
  constructor
  · have hh : (rc n (rc n v)).Nodup := h.symm ▸ hp.1
    unfold rc at hh
    have hmap := List.nodup_reverse.mp hh
    exact List.Nodup.of_map _ hmap
  · intro k
    simp only [rc,List.mem_reverse,List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      have := (hp.2 a).mp ha
      unfold flip; omega
    · intro hk
      exact ⟨flip n k, (hp.2 _).mpr (by unfold flip; omega), flip_flip hk⟩

theorem legal_append (u : List Nat) (a b c : Nat) :
    legal (u ++ [a,b,c]) ↔ legal (u ++ [a,b]) ∧
      ((b < a ∧ a < c) ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a)) := by
  match u with
  | [] => simp [legal]
  | [x] => simp [legal]
  | [x,y] => simp [legal, and_assoc]
  | x::y::z::t =>
    simp only [List.cons_append]
    rw [legal]
    conv_rhs => rw [legal]
    have h := legal_append (y::z::t) a b c
    simp only [List.cons_append] at h
    rw [h, and_assoc]
termination_by u.length

theorem rc_legal {n : Nat} (v : List Nat) (hp : ∀ k ∈ v, k < n) :
    legal (rc n v) ↔ good v := by
  match v with
  | [] | [_] | [_,_] => simp [rc,legal,good]
  | x :: y :: z :: xs =>
    have hx := hp x (by simp)
    have hy := hp y (by simp)
    have hz := hp z (by simp)
    have hh := rc_legal (n:=n) (y::z::xs) (fun k hk => hp k (List.mem_cons_of_mem _ hk))
    simp only [rc, List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,
      List.nil_append] at hh ⊢
    rw [legal_append,hh,good,and_comm]
    apply and_congr_left'
    unfold flip; omega
termination_by v.length

theorem rc_last {n : Nat} (v : List Nat) (hp : ∀ k ∈ v, k < n) :
    lastUp (rc n v) = firstUp v := by
  have app (u : List Nat) (a b : Nat) : lastUp (u ++ [a,b]) = firstUp [a,b] := by
    induction u with
    | nil => rfl
    | cons c cs ih =>
      cases cs with
      | nil => rfl
      | cons d ds =>
        cases ds <;> exact ih
  match v with
  | [] | [_] => simp [rc,firstUp,lastUp]
  | x::y::xs =>
    have hx := hp x (by simp)
    have hy := hp y (by simp)
    simp only [rc, List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,
      List.nil_append,app,firstUp,flip]
    split <;> split <;> omega

theorem rc_first {n : Nat} {v : List Nat} (hp : perm n v) :
    firstUp (rc n v) = lastUp v := by
  rw [← rc_last _ (fun k hk => ((rc_perm hp).2 k).mp hk), rc_rc hp]

/-- Exact finite family, in ordinary (left-to-right) coordinates, zero-based. -/
def family (n : Nat) := (W n).image (rc n)

theorem family_spec (n : Nat) (v : List Nat) :
    v ∈ family n ↔ v.Perm (List.range n) ∧ legal v := by
  rw [family, Finset.mem_image,← perm_iff]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨hp,hg⟩ := (mem_W n w).mp hw
    exact ⟨rc_perm hp,(rc_legal w (fun k => (hp.2 k).mp)).mpr hg⟩
  · rintro ⟨hp,hl⟩
    have hh := (rc_legal (rc n v) (fun k => ((rc_perm hp).2 k).mp))
    rw [rc_rc hp] at hh
    exact ⟨rc n v, (mem_W _ _).mpr ⟨rc_perm hp,hh.mp hl⟩,rc_rc hp⟩

theorem rc_sum (f : List Nat → Nat) (n : Nat) :
    ∑ v ∈ family n, f v = ∑ v ∈ W n, f (rc n v) := by
  apply Finset.sum_image
  intro v hv w hw e
  rw [← rc_rc ((mem_W n v).mp hv).1, e, rc_rc ((mem_W n w).mp hw).1]

def total (n : Nat) := (family n).card
def starts (n : Nat) := ((family n).filter (fun v => firstUp v = 1)).card
def matching (n : Nat) := ((family n).filter (fun v => triples v % 2 = n % 2)).card

theorem last_le (v : List Nat) : lastUp v ≤ 1 := by
  match v with
  | [] | [_] => exact Nat.zero_le _
  | x::y::xs => exact (flags x y xs).2

theorem total_eq (n : Nat) : total n = count false n := by
  simpa [total,count,mark] using rc_sum (fun _ => 1) n

theorem starts_eq (n : Nat) : starts n = count true n := by
  have h := rc_sum (fun v => if firstUp v = 1 then 1 else 0) n
  rw [sum_boole,Nat.cast_id] at h
  change starts n = _ at h
  rw [h,count]
  apply sum_congr rfl
  intro v hv
  rw [rc_first ((mem_W n v).mp hv).1]
  have ht := last_le v
  simp only [mark, if_true]
  split <;> omega

theorem starts_bounds (n : Nat) (hn : 173 ≤ n) :
    3587965095278357876610 * total n ≤ 10^22 * starts n ∧
    10^22 * starts n ≤ 3587965095278357876690 * total n := by
  rw [total_eq, starts_eq]
  exact count_sandwich n hn

#print axioms family_spec
#print axioms starts_bounds
end Class10

/- Parity -/
namespace Class10
open Finset
set_option maxHeartbeats 2000000

theorem matching_sum (m : Nat) :
    matching (m+2) =
    ∑ v ∈ W (m+2), if lastUp v = firstUp v then 1 else 0 := by
  have h := rc_sum (fun v => if triples v % 2 = (m+2) % 2 then 1 else 0) (m+2)
  rw [sum_boole,Nat.cast_id] at h
  change matching (m+2) = _ at h
  rw [h]
  apply sum_congr rfl
  intro v hv
  have hp := ((mem_W _ _).mp hv).1
  have hl := ((family_spec _ _).mp (show rc (m+2) v ∈ family (m+2) from
      mem_image_of_mem _ hv)).2
  have hlen := perm_len (rc_perm hp)
  have hpar : triples (rc (m+2) v) % 2 = (m+2) % 2 ↔
      firstUp (rc (m+2) v) = lastUp (rc (m+2) v) := by
    generalize rc (m+2) v = w at *
    match w with
    | [] | [_] => simp at hlen
    | a::b::xs =>
      have hh := parity_iff a b xs hl
      rw [hlen] at hh
      exact hh
  simp only [hpar,rc_first hp,rc_last _ (fun k => (hp.2 k).mp)]

theorem parity_counts (m : Nat) :
    matching (m+2) + 2 * starts (m+1) = starts (m+2) + total (m+1) := by
  rw [matching_sum, starts_eq,starts_eq,total_eq]
  unfold count
  rw [split_sum, split_sum (mark true), mul_sum]
  let t := fun v : List Nat => if lastUp v = firstUp v then 1 else 0
  have hi : (∑ v ∈ W m, ∑ z ∈ range (v.headD 0 + 1), t (pair m z v)) =
            ∑ v ∈ W m, ∑ z ∈ range (v.headD 0 + 1), mark true (pair m z v) := by
    apply sum_congr rfl
    intro v hv
    apply sum_congr rfl
    intro z hz
    have h := head_le ((mem_W _ _).mp hv).1
    rw [mem_range] at hz
    have hu : firstUp (pair m z v) = 1 := by
      simp [firstUp,pair,show z < m+1 by omega]
    dsimp only [t,mark]
    rw [hu]
    have hh := last_le (pair m z v)
    simp only [if_true]
    split <;> omega
  have ho : (∑ v ∈ W (m+1), t ((m+1)::v)) + (∑ v ∈ W (m+1), 2 * mark true v) =
      (∑ v ∈ W (m+1), mark true ((m+1)::v)) + ∑ v ∈ W (m+1), mark false v := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    have hp := ((mem_W _ _).mp hv).1
    have he : firstUp ((m+1)::v) = 0 := by
      cases v with
      | nil => rfl
      | cons x xs =>
        have hx := (hp.2 x).mp (by simp)
        simp [firstUp,show ¬ m+1 < x by omega]
    have hh := last_top (v:=v) (m:=m+1) (fun k => (hp.2 k).mp)
    have he' := last_le v
    simp only [t,he,hh,mark,if_true,Bool.false_eq_true,if_false]
    split <;> omega
  dsimp only [t] at hi ho
  rw [hi]
  omega

theorem matching_bounds (m : Nat) (hm : 172 ≤ m) :
    lower * total (m+2) ≤ scale * matching (m+2) ∧
    scale * matching (m+2) ≤ upper * total (m+2) + (scale - 2 * lower) * total (m+1) := by
  have e := congrArg (fun z : Nat => 10^22 * z) (parity_counts m)
  dsimp only at e
  simp only [Nat.mul_add, Nat.mul_left_comm (10^22) 2] at e
  have h := starts_bounds (m+2) (by omega)
  have h' := starts_bounds (m+1) (by omega)
  unfold lower scale upper
  norm_num at *
  omega

#print axioms parity_counts
#print axioms matching_bounds
end Class10

/- Growth -/
/- An independent lower bound for consecutive count ratios.  No assumptions
   about a normal limit, Lambert W, or the estimates in the manuscript. -/
namespace Class10
open Finset Filter
set_option maxHeartbeats 1800000

theorem total_rec : Rec total := by
  have he : total = count false := funext total_eq
  rw [he]
  exact count_rec false

theorem total_pos (n : Nat) : 0 < total n := by
  induction n with
  | zero => rw [total_eq]; simp [count,W,mark]
  | succ n ih =>
    rw [total_rec n, S, sum_range_succ']
    simp only [Nat.sub_zero, Nat.mul_zero, Nat.choose_zero_right, Nat.one_mul]
    omega

def X (n : Nat) : ℝ := total n
def term (m i : Nat) : ℝ := (m-i).choose i * X (m-2*i)
noncomputable def H (n : Nat) : ℝ := ∑ j ∈ range n, (1:ℝ) / (j+1)
noncomputable def R (n : Nat) : ℝ := (if n = 0 then 35 else 48) + H n
noncomputable def E (m : Nat) : ℝ := 1 / ((m:ℝ)+1)

theorem xpos (n : Nat) : 0 < X n := by
  unfold X; exact_mod_cast total_pos n

theorem xrec (m : Nat) :
    X (m+1) = (bonus (m+1):ℝ) + ∑ i ∈ range (m/2+1), term m i := by
  unfold X term
  rw [total_rec m, S]
  push_cast
  rfl

theorem hpos (n : Nat) : 0 ≤ H n := by
  unfold H; exact sum_nonneg (by intros; positivity)

theorem hgap (j d : Nat) : H (j+d) ≤ H j + (d:ℝ) / (j+1) := by
  unfold H
  rw [sum_range_add]
  apply add_le_add_left
  calc
    _ ≤ ∑ _i ∈ range d, (1:ℝ) / (j+1) := by
      apply sum_le_sum; intro i _
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    _ = _ := by simp; ring

theorem rmax (n : Nat) : R n ≤ 48 + (n:ℝ) := by
  have h := hgap 0 n
  simp [H] at h
  have h2 : H n ≤ (n:ℝ) := by simpa [H] using h
  unfold R
  split <;> linarith

theorem rstep (m : Nat) (hm : 1 ≤ m) : R (m+1) = R m + E m := by
  simp [R,H,E,show m ≠ 0 by omega,sum_range_succ,add_assoc]

theorem weight_gain (m i : Nat) (hi : 1 ≤ i) (him : 2*i ≤ m) :
    (R (m+1) + 12 * E m) * ((m-i).choose i : ℝ) ≤
    R (m-2*i) * ((m+1-i).choose i : ℝ) := by
  let j := m-2*i
  have hj : m = j+2*i := by unfold j; omega
  have hj' : j ≤ m := by omega
  have hgap' := hgap j (2*i+1)
  rw [show j+(2*i+1) = m+1 by omega] at hgap'
  push_cast at hgap'
  have hE : E m ≤ 1 / ((j:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj' 1)
  have hx : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hr : (35:ℝ) ≤ R j := by
    unfold R; have := hpos j
    split <;> linarith
  have hd : (R (m+1) - R j) * ((j:ℝ)+1) ≤ 16 * (i:ℝ) := by
    have t : (H (m+1) - H j) * ((j:ℝ)+1) ≤ 2*(i:ℝ)+1 :=
      (le_div_iff₀ (by positivity)).mp (by linarith)
    unfold R
    rw [if_neg (show m+1 ≠ 0 by omega)]
    split
    · rename_i h; rw [h] at t ⊢; push_cast at *; linarith
    · linarith
  have hs : (R (m+1) + 12 * E m) * ((j:ℝ)+1) ≤ R j * (j+1+(i:ℝ)) := by
    have t := (le_div_iff₀ (by positivity : (0:ℝ) < j+1)).mp hE
    nlinarith [mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ i)]
  have he : (j+1+i) * (m-i).choose i = (m+1-i).choose i * (j+1) := by
    rw [show m-i = i+j by omega, show m+1-i = i+(j+1) by omega,
      Nat.choose_symm_add, Nat.choose_symm_add (a:=i) (b:=j+1),
      show j+1+i = (i+j).succ by omega]
    exact Nat.succ_mul_choose_eq (i+j) j
  have he' : ((j:ℝ)+1+i) * ((m-i).choose i:ℝ) =
      ((m+1-i).choose i:ℝ) * (j+1) := by exact_mod_cast he
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < j+1 by positivity)
  calc
    _ = (R (m+1) + 12 * E m) * (j+1:ℝ) * ((m-i).choose i:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ (m-i).choose i)
    _ = _ := by rw [mul_assoc,he',← mul_assoc]

theorem next_term (m i : Nat) (hi : 1 ≤ i) (him : 2*i ≤ m)
    (h : R (m-2*i) * X (m-2*i) ≤ 36 * X (m-2*i+1)) :
    (R (m+1) + 12 * E m) * term m i ≤ 36 * term (m+1) i := by
  unfold term
  rw [show m+1-2*i = m-2*i+1 by omega,← mul_assoc]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_gain m i hi him) (xpos _).le
    _ = _ := mul_right_comm (R (m-2*i)) ((m+1-i).choose i:ℝ) (X (m-2*i))
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (m+1-i).choose i)
    _ = _ := by ring

end Class10

/- Escape -/
namespace Class10
open Finset Filter
set_option maxHeartbeats 2000000

def D (m : Nat) : ℝ := ∑ i ∈ range (m/2), term m (i+1)

theorem xsplit (m : Nat) :
    X (m+1) = (bonus (m+1):ℝ) + (D m + X m) := by
  rw [xrec m, sum_range_succ']
  simp [term,D]

theorem next_D (m : Nat)
    (ih : ∀ j ≤ m, R j * X j ≤ 36 * X (j+1)) :
    (R (m+1) + 12 * E m) * D m ≤ 36 * D (m+1) := by
  unfold D
  rw [Finset.mul_sum, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range (m/2), 36 * term (m+1) (i+1) := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      exact next_term _ _ (by omega) (by omega) (ih _ (by omega))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro i _ _
      unfold term
      have h : ∀ j, 0 ≤ X j := fun j => (xpos j).le
      exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (h _))

theorem row_total (n : Nat) : ((rows n).getD 0 (0,0)).1 = total n := by
  rw [rows_spec (A:=total) (B:=starts) (by simp [total_eq,count,W,mark])
    (by simp [starts_eq,count,W,mark,lastUp,firstUp]) total_rec
    (by rw [show starts = count true from funext starts_eq]; exact count_rec true)
    n 0 (by omega)]
  simp

def smallA (n : Nat) : Nat := ((rows n).getD 0 (0,0)).1

theorem bases : ∀ k : Fin 10, (if k.val = 0 then 35 else 48+k.val) * smallA k.val ≤
    36 * smallA (k.val+1) := by decide +kernel

theorem initial (n : Nat) (h : n < 10) : R n * X n ≤ 36 * X (n+1) := by
  have h' := bases ⟨n,h⟩
  simp only [smallA,row_total] at h'
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    simp [R,H,X]
    norm_num at h'
    exact_mod_cast h'
  · rw [if_neg (by omega)] at h'
    exact (mul_le_mul_of_nonneg_right (rmax n) (xpos n).le).trans
      (by unfold X; exact_mod_cast h')

theorem advance (m : Nat) (hm : 9 ≤ m)
    (ih : ∀ j ≤ m, R j * X j ≤ 36 * X (j+1)) :
    4 * X m ≤ 3 * X (m+1) := by
  have hr : 48 ≤ R m := by
    rw [R, if_neg (by omega)]
    linarith [hpos m]
  linarith [ih m le_rfl, mul_le_mul_of_nonneg_right hr (xpos m).le]

theorem cushion (m : Nat) (hm : 9 ≤ m)
    (ih : ∀ j ≤ m, R j * X j ≤ 36 * X (j+1)) :
    ((m:ℝ)+1) * (48+((m:ℝ)+1))+12 ≤ X (m+1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h : smallA 10 = 1414 := by decide +kernel
    rw [smallA,row_total] at h
    norm_num [X,h]
  | succ m hm h =>
    have hh := h (fun j hj => ih j (by omega))
    have hp := advance (m+1) (by omega) ih
    have hn : (9:ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    nlinarith

/-- A weak logarithmic lower bound suffices for our purpose. -/
theorem growth (n : Nat) : R n * X n ≤ 36 * X (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n < 10
    · exact initial _ low
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hm : 9 ≤ m := by omega
    have ih' : ∀ j ≤ m, R j * X j ≤ 36 * X (j+1) :=
      fun j hj => ih j (by omega)
    have ha := advance m hm ih'
    have hp := cushion m hm ih'
    have hE : 0 < E m := by unfold E; positivity
    have hRp : 0 < R (m+1) := by
      rw [R, if_neg (by omega)]; linarith [hpos (m+1)]
    have hE' : R (m+1) + 12 * E m ≤ E m * X (m+1) := by
      have hr := rmax (m+1)
      push_cast at hr
      unfold E
      field_simp
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have he : (bonus (m+1):ℝ) ≤ 1 := by exact_mod_cast bonus_le _
    have hd := next_D m ih'
    have hx := ih' m le_rfl
    rw [show R m = R (m+1) - E m by rw [rstep m (by omega)]; ring] at hx
    have h1 := xsplit m
    have h2 := xsplit (m+1)
    have h3 := mul_le_mul_of_nonneg_left he
      (show 0 ≤ R (m+1) + 12 * E m by positivity)
    have h4 : 13 * X m ≤ 11 * X (m+1) := by linarith [xpos m]
    rw [Nat.succ_eq_add_one]
    linarith only [hd,hx,hE',h2,h3,mul_le_mul_of_nonneg_left h4 hE.le,
      congrArg (fun z => (R (m+1) + 12 * E m) * z) h1,
      Nat.cast_nonneg (α := ℝ) (bonus (m+1+1))]

theorem vanishing : Tendsto (fun n => X n / X (n+1)) atTop (nhds 0) := by
  have hr : Tendsto R atTop atTop := by
    have hh : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 hh b] with n hn
    unfold R; split <;> linarith
  have hz : Tendsto (fun n => 36 / R n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
  · exact fun n => div_nonneg (xpos n).le (xpos _).le
  · intro n
    have hp : 0 < R n := by unfold R; split <;> linarith [hpos n]
    rw [div_le_div_iff₀ (xpos _) hp,mul_comm (X n)]
    exact growth n

#print axioms growth
#print axioms vanishing
end Class10

/- Main -/
namespace Class10
open Filter
set_option maxHeartbeats 1400000

/-- Direct probability for the actual number of decreasing triples. -/
noncomputable def prob (n : Nat) : ℝ := (matching n : ℝ) / total n
noncomputable def qLo : ℝ := 35879650952783578766 / 10^20
noncomputable def qHi : ℝ := 35879650952783578767 / 10^20

theorem numeric_bounds (n : Nat) (hn : 174 ≤ n) :
    qLo + 1/10^21 ≤ prob n ∧
    prob n ≤ qHi - 1/10^21 + X (n-1) / X n := by
  have h := matching_bounds (n-2) (by omega)
  rw [show n-2+2=n by omega,show n-2+1=n-1 by omega] at h
  have hp : (0:ℝ) < total n := xpos n
  have h1 : (lower:ℝ) * total n ≤ (scale:ℝ) * matching n := by exact_mod_cast h.1
  have h2 : (scale:ℝ) * matching n ≤ (upper:ℝ)*total n +
      ((scale - 2*lower:Nat):ℝ)*total (n-1) := by exact_mod_cast h.2
  unfold prob qLo qHi X
  rw [← sub_le_iff_le_add,← sub_div,le_div_iff₀ hp,div_le_iff₀ hp]
  norm_num [scale,upper,lower] at h1 h2 ⊢
  constructor
  · linarith
  · linarith [Nat.cast_nonneg (α := ℝ) (total (n-1))]

/-- No existence-of-limit hypothesis. There is one cutoff beyond which the
    same 20 decimal digits work for every length. -/
theorem eventual_interval :
    ∀ᶠ n in atTop,
      qLo + 1/10^21 ≤ prob n ∧ prob n ≤ qHi - 1/10^22 := by
  have h := vanishing.eventually (gt_mem_nhds (show (0:ℝ) < 9/10^22 by norm_num))
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (m+174)] with n hn
  have he : X (n-1) / X n < 9 / (10:ℝ)^22 := by
    have hx : X (n-1) / X (n-1+1) < 9 / (10:ℝ)^22 := hm (n-1) (by omega)
    rw [show n-1+1 = n by omega] at hx
    exact hx
  obtain ⟨l,u⟩ := numeric_bounds n (by omega)
  exact ⟨l, by linarith⟩

/-- The same result, with every definition from the original experiment
    visible, and with an explicit existential cutoff. -/
theorem bias :
    ∃ N : Nat, ∀ n ≥ N,
      let p : ℝ := (((family n).filter (fun v => triples v % 2 = n % 2)).card : ℝ) /
        (family n).card
      35879650952783578766 / 10^20 < p ∧ p < 35879650952783578767 / 10^20 := by
  apply eventually_atTop.mp
  filter_upwards [eventual_interval] with n hn
  change qLo < prob n ∧ prob n < qHi
  constructor <;> linarith [hn.1,hn.2]

theorem any_limit (L : ℝ) (h : Tendsto prob atTop (nhds L)) :
    qLo < L ∧ L < qHi := by
  have hl := ge_of_tendsto h (eventual_interval.mono (fun _ hx => hx.1))
  have hu := le_of_tendsto h (eventual_interval.mono (fun _ hx => hx.2))
  constructor <;> linarith

#print axioms family_spec
#print axioms starts_bounds
#print axioms matching_bounds
#print axioms eventual_interval
#print axioms bias
#print axioms any_limit
end Class10

/- Threshold -/
namespace Class10
open Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem pair_scan_spec (m : Nat) (xs : List (Nat × Nat)) (h : scanPairs m xs = true) :
    ∀ j ≤ m, adj (m-j) (xs.getD (j+1) (0,0)) (xs.getD j (0,0)) = true := by
  induction m generalizing xs with
  | zero =>
    match xs with
    | [] | [_] => simp [scanPairs] at h
    | y::x::ys =>
      intro j hj
      have eq : j = 0 := by omega
      simpa [scanPairs,eq] using h
  | succ m ih =>
    match xs with
    | [] | [_] => simp [scanPairs] at h
    | y::x::ys =>
      simp only [scanPairs,Bool.and_eq_true] at h
      intro j hj
      cases j with
      | zero => simpa using h.1
      | succ j =>
        rw [List.getD_cons_succ,List.getD_cons_succ,Nat.succ_sub_succ]
        exact ih (x::ys) h.2 j (by omega)

theorem adj_spec (i : Nat) (hi : i ≤ 255) :
    adj i (total i, starts i) (total (i+1), starts (i+1)) = true := by
  have h := pair_scan_spec 255 (rows 256) checkedBoth.2 (255-i) (by omega)
  have g := rows_spec (A:=total) (B:=starts) (by simp [total_eq,count,W,mark])
    (by simp [starts_eq,count,W,mark,lastUp,firstUp]) total_rec
    (by rw [show starts = count true from funext starts_eq]; exact count_rec true) 256
  rw [g (255-i+1) (by omega),g (255-i) (by omega),
      show 256-(255-i+1) = i by omega,show 256-(255-i) = i+1 by omega] at h
  simpa only [show 255-(255-i) = i by omega] using h

theorem shifted (m : Nat) : S (fun j => total (j+1)) m ≤ total (m+2) := by
  rw [total_rec (m+1)]
  apply le_trans _ (Nat.le_add_left _ _)
  unfold S
  calc
    _ ≤ ∑ i ∈ range (m/2+1), (m+1-i).choose i * total (m+1-2*i) := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      rw [show m+1-2*i=m-2*i+1 by omega]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)

theorem factor_seven (n : Nat) (hn : 173 ≤ n) : 7 * total n ≤ total (n+1) := by
  have b := general_bound (B:=fun j => total (j+1)) total_rec shifted
    7 1 (by decide +kernel)
  simp only [Nat.one_mul] at b
  apply (b ?_ n).2.1 hn
  intro i hi
  have h := adj_spec i hi
  simp only [adj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, fun e => h.1.1.1.2.resolve_left (by omega),
                      fun e => h.1.1.2.resolve_left (by omega)⟩

/-- The integer inequality avoids any rounding or division by zero. -/
theorem cutoff_counts (n : Nat) (hn : 93 ≤ n) :
    5 * matching n < 2 * total n := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 2 := ⟨n-2,by omega⟩
  by_cases h : m+1 ≤ 255
  · have hs := adj_spec (m+1) h
    simp only [adj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
    have ht := hs.1.2.resolve_left (by omega)
    rw [show m+1+1 = m+2 by omega] at ht
    have hp := parity_counts m
    omega
  · have hb := (matching_bounds m (by omega)).2
    have hx := factor_seven (m+1) (by omega)
    rw [show m+1+1 = m+2 by omega] at hx
    have hp := total_pos (m+2)
    norm_num [scale,upper,lower] at hb
    omega

theorem above (m : Nat) (hm : m+1 = 91) : 2 * total (m+2) < 5 * matching (m+2) := by
  have hs := adj_spec (m+1) (by omega)
  simp only [adj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
  have ht := hs.2.resolve_left (by omega)
  rw [show m+1+1 = m+2 by omega] at ht
  have hp := parity_counts m
  omega

theorem above_real (n : Nat) (hb : 2 * total n < 5 * matching n) :
    2/5 < prob n := by
  rw [prob,lt_div_iff₀ (show 0 < (total n : ℝ) from xpos n)]
  have h : 2 * (total n : ℝ) < 5 * matching n := by exact_mod_cast hb
  linarith

theorem just_before (n : Nat) (he : n = 92) : 2/5 < prob n := by
  have h := above_real (n-2+2) (above (n-2) (by omega))
  rw [show n-2+2=n by omega] at h
  exact h

theorem thereafter (n : Nat) (hn : 93 ≤ n) : prob n < 2/5 := by
  rw [prob,div_lt_iff₀ (show 0 < (total n : ℝ) from xpos n)]
  have h : 5 * (matching n : ℝ) < 2 * total n := by exact_mod_cast cutoff_counts n hn
  linarith

/-- 93 is the least cutoff after which the probability stays below 40 percent. -/
theorem sharp_cutoff :
    2/5 < prob 92 ∧ ∀ n ≥ 93, prob n < 2/5 :=
  ⟨just_before 92 rfl, thereafter⟩

#print axioms factor_seven
#print axioms sharp_cutoff
end Class10

/- Difference -/
/- Exact difference between the two probabilities. Separation of the
   unconditional small error from the still open convergence step in Lean. -/
namespace Class10
open Filter
set_option maxHeartbeats 1600000

noncomputable def firstProb (n : Nat) : ℝ := (starts n:ℝ) / X n

theorem difference (m : Nat) :
    prob (m+2) - firstProb (m+2) =
      (1 - 2 * firstProb (m+1)) * (X (m+1) / X (m+2)) := by
  have e : (matching (m+2):ℝ) + 2 * starts (m+1) =
      (starts (m+2):ℝ) + total (m+1) := by exact_mod_cast parity_counts m
  have h := (xpos (m+1)).ne'
  have k := (xpos (m+2)).ne'
  unfold prob firstProb
  unfold X at *
  field_simp
  linarith

theorem first_range (n : Nat) : 0 ≤ firstProb n ∧ firstProb n ≤ 1 := by
  unfold firstProb
  constructor
  · exact div_nonneg (by positivity) (xpos n).le
  · rw [div_le_iff₀ (xpos n),one_mul]
    unfold X
    exact_mod_cast (show starts n ≤ total n from Finset.card_filter_le _ _)

theorem gap_vanishes : Tendsto (fun n => prob n - firstProb n) atTop (nhds 0) := by
  have h : Tendsto (fun n : Nat => n-1) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a+1)] with n hn
    omega
  have h' := vanishing.comp h
  change Tendsto (fun n => X (n-1) / X (n-1+1)) atTop (nhds 0) at h'
  have hu : ∀ᶠ n in atTop, |prob n - firstProb n| ≤ X (n-1) / X (n-1+1) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨m,rfl⟩ : ∃ m : Nat, n=m+2 := ⟨n-2,by omega⟩
    rw [difference,abs_mul,show m+2-1=m+1 by omega,
        abs_of_pos (div_pos (xpos _) (xpos _))]
    obtain ⟨hl,hr⟩ := first_range (m+1)
    have hc : |1-2*firstProb (m+1)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    simpa using mul_le_mul_of_nonneg_right hc (div_pos (xpos (m+1)) (xpos (m+2))).le
  have hneg : Tendsto (fun n => -(X (n-1) / X (n-1+1))) atTop (nhds 0) := by
    simpa using h'.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg h'
  · exact hu.mono fun n hx => (abs_le.mp hx).1
  · exact hu.mono fun n hx => (abs_le.mp hx).2

theorem same_limit (L : ℝ) :
    Tendsto prob atTop (nhds L) ↔ Tendsto firstProb atTop (nhds L) := by
  constructor
  · intro hp
    simpa only [sub_zero,sub_sub_cancel] using hp.sub gap_vanishes
  · intro hp
    simpa only [zero_add,sub_add_cancel] using gap_vanishes.add hp

#print axioms difference
#print axioms gap_vanishes
#print axioms same_limit
end Class10

/- Weighted -/
/- The marked recurrence for the entire deficit distribution, with weights
   in any commutative semiring (including real/complex and polynomials). -/
namespace Class10
open Finset
set_option maxHeartbeats 1500000

def deficit (v : List Nat) := v.length - 2 * asc v

theorem asc_bound (v : List Nat) (hl : legal v) : 2 * asc v ≤ v.length := by
  match v with
  | [] | [_] => simp [asc]
  | a::b::xs =>
    have he := identity a b xs hl
    obtain ⟨hf,ht⟩ := flags a b xs
    omega

theorem deficit_calc (v : List Nat) (hl : legal v) : deficit v + 2 * asc v = v.length :=
  Nat.sub_add_cancel (asc_bound v hl)

theorem asc_snoc (u : List Nat) (a b : Nat) :
    asc (u ++ [a,b]) = (if a < b then 1 else 0) + asc (u ++ [a]) := by
  match u with
  | [] => simp [asc, firstUp]
  | [x] => simp [asc,firstUp,add_comm]
  | x::y::xs =>
    have h := asc_snoc (y::xs) a b
    simp only [List.cons_append] at h ⊢
    rw [asc, h]
    conv_rhs => rw [asc]
    simp only [firstUp]
    omega
termination_by u.length

theorem rc_asc {n : Nat} (v : List Nat) (hp : ∀ k ∈ v, k < n) :
    asc (rc n v) = asc v := by
  match v with
  | [] | [_] => simp [rc,asc]
  | a::b::xs =>
    have h := rc_asc (n:=n) (b::xs) (fun k hk => hp k (List.mem_cons_of_mem a hk))
    have ha := hp a (by simp)
    have hb := hp b (by simp)
    simp only [rc,List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,
      List.nil_append] at h ⊢
    rw [asc_snoc,h]
    conv_rhs => rw [asc]
    simp only [firstUp,flip]
    split <;> split <;> omega
termination_by v.length

theorem rc_deficit {n : Nat} {v : List Nat} (hp : perm n v) :
    deficit (rc n v) = deficit v := by
  rw [deficit,rc_asc v (fun k => (hp.2 k).mp)]
  simp [rc,deficit]

theorem internal_bound {n : Nat} {v : List Nat} (hv : v ∈ W n) :
    2 * asc v ≤ v.length := by
  obtain ⟨hp,hg⟩ := (mem_W _ _).mp hv
  have hh := asc_bound (rc n v) ((rc_legal v (fun k => (hp.2 k).mp)).mpr hg)
  rw [rc_asc v (fun k => (hp.2 k).mp)] at hh
  simpa only [rc,List.length_reverse,List.length_map] using hh

theorem asc_top {m : Nat} {v : List Nat} (h : ∀ x ∈ v, x < m) :
    asc (m::v) = asc v := by
  cases v with
  | nil => rfl
  | cons x xs =>
    have hh := h x (by simp)
    rw [asc]
    simp [firstUp,show ¬m < x by omega]

theorem deficit_top {n : Nat} {v : List Nat} (hv : v ∈ W n) :
    deficit (n::v) = deficit v + 1 := by
  have hp := ((mem_W _ _).mp hv).1
  have hm := internal_bound hv
  rw [deficit, asc_top (fun x => (hp.2 x).mp),List.length_cons,deficit]
  omega

theorem asc_bump (z : Nat) (v : List Nat) : asc (v.map (bump z)) = asc v := by
  match v with
  | [] | [_] => simp [asc]
  | a::b::t =>
    have h := asc_bump z (b::t)
    simp only [List.map_cons] at h ⊢
    rw [asc, h]
    conv_rhs => rw [asc]
    simp only [firstUp,bump_lt]
termination_by v.length

theorem deficit_pair {n z : Nat} {v : List Nat} (hv : v ∈ W n) (hz : z ≤ v.headD 0) :
    deficit (pair n z v) = deficit v := by
  have hp := ((mem_W _ _).mp hv).1
  have hzn := hz.trans (head_le hp)
  have hi := (insert_at hzn _).mpr hp
  have hle : ∀ x ∈ v.map (bump z), x < n+1 :=
    fun x hx => (hi.2 x).mp (List.mem_cons_of_mem _ hx)
  simp only [pair,deficit,List.length_cons,List.length_map]
  rw [asc,asc_top hle,asc_bump,firstUp,if_pos (by omega)]
  omega

variable {K : Type} [CommSemiring K]

theorem split_weight (f : List Nat → K) (n : Nat) :
    ∑ v ∈ W (n+2), f v =
    (∑ v ∈ W (n+1), f ((n+1)::v)) +
    ∑ v ∈ W n, ∑ z ∈ range (v.headD 0 + 1), f (pair n z v) := by
  have hd : Disjoint ((W (n+1)).image (List.cons (n+1))) ((pairs (W n)).image (build n)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨w,z⟩,hw,he⟩ := mem_image.mp hy
    obtain ⟨hmem,hz⟩ := pairmem.mp hw
    have hh := head_le ((mem_W n w).mp hmem).1
    simp only [build,pair,List.cons.injEq] at he
    omega
  rw [W,sum_union hd,sum_image (by intro a _ b _ e; exact (List.cons.inj e).2),
    sum_image (by intro a _ b _ e; exact build_inj n e)]
  simp only [pairs,sum_sigma,build]


theorem rc_weight (f : List Nat → K) (n : Nat) :
    ∑ v ∈ family n, f v = ∑ v ∈ W n, f (rc n v) := by
  apply Finset.sum_image
  intro v hv w hw e
  rw [← rc_rc ((mem_W n v).mp hv).1, e, rc_rc ((mem_W n w).mp hw).1]



/-- With b=false count all permutations. With b=true mark an initial ascent. -/
def Y (b : Bool) (x : K) (n : Nat) : K :=
  ∑ v ∈ family n, (↑(if b then firstUp v else 1 : Nat) : K) * x ^ deficit v

def wt (b : Bool) (x : K) (v : List Nat) : K := (mark b v : K) * x ^ deficit v

theorem Y_eq (b : Bool) (x : K) (n : Nat) :
    Y b x n = ∑ v ∈ W n, wt b x v := by
  unfold Y
  rw [rc_weight]
  apply sum_congr rfl
  intro v hv
  have hp := ((mem_W _ _).mp hv).1
  rw [rc_first hp,rc_deficit hp]
  rfl

def G (b : Bool) (x : K) (n r : Nat) : K :=
  if n = 0 then 1 else ∑ v ∈ W n, ((v.headD 0 + r).choose r : K) * wt b x v

theorem wt_top (b : Bool) (x : K) {n : Nat} {v : List Nat} (hv : v ∈ W n) :
    wt b x (n::v) = x * wt b x v := by
  rw [wt,mark_top b hv,deficit_top hv,pow_succ,wt]
  ac_rfl

theorem wt_pair (b : Bool) (x : K) {n z : Nat} {v : List Nat} (hv : v ∈ W n)
    (hz : z ≤ v.headD 0) :
    wt b x (pair n z v) = if n = 0 then 1 else wt b x v := by
  rw [wt,mark_pair b hv hz,deficit_pair hv hz]
  by_cases h : n = 0
  · subst n
    have he : v = [] := by simpa [W] using hv
    simp [he,deficit]
  · simp only [if_neg h,wt]

theorem G_step (b : Bool) (x : K) (m r : Nat) :
    G b x (m+2) r = ((m+1+r).choose r : K) * (x * Y b x (m+1)) + G b x m (r+1) := by
  unfold G
  rw [if_neg (show m+2 ≠ 0 by omega),split_weight,Y_eq,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro v hv
    simp only [List.headD_cons,wt_top b x hv]
  · have eq : ∀ v ∈ W m, (∑ z ∈ range (v.headD 0 + 1),
        (((pair m z v).headD 0 + r).choose r : K) * wt b x (pair m z v)) =
        ((v.headD 0 + r + 1).choose (r+1): K) * (if m = 0 then 1 else wt b x v) := by
      intro v hv
      rw [← Nat.sum_range_add_choose, Nat.cast_sum,sum_mul]
      apply sum_congr rfl
      intro z hz
      rw [wt_pair b x hv (by simpa [Nat.lt_succ_iff] using hz)]
      rfl
    rw [sum_congr rfl eq]
    by_cases h : m = 0
    · subst m
      simp [W]
    · simp only [if_neg h,add_assoc]

theorem G_formula (b : Bool) (x : K) (m r : Nat) :
    G b x (m+1) r = (bonus (m+1) : K) +
      ∑ i ∈ range (m/2+1), ((m-i+r).choose (r+i):K) * (x * Y b x (m-2*i)) := by
  match m with
  | 0 =>
    cases b <;> simp [G,Y_eq,W,bonus,wt,mark,lastUp,firstUp,deficit,asc]
  | 1 =>
    rw [G_step]
    simp [G,bonus,add_comm]
  | k+2 =>
    rw [show k+2+1 = k+1+2 by omega,G_step,G_formula b x k (r+1),
        show (k+2)/2 = k/2+1 by omega]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.sub_zero,Nat.mul_zero,Nat.add_zero]
    have hbonus : bonus (k+1) = bonus (k+1+2) := by
      unfold bonus; split <;> split <;> omega
    have eq' : ∀ i ∈ range (k/2+1),
        ((k+2-(i+1)+r).choose (r+(i+1)):K) * (x * Y b x (k+2-2*(i+1))) =
        ((k-i+(r+1)).choose (r+1+i):K) * (x * Y b x (k-2*i)) := by
      intro i hi
      rw [mem_range] at hi
      rw [show k+2-(i+1)+r = k-i+(r+1) by omega,show r+(i+1)=r+1+i by omega,
          show k+2-2*(i+1)=k-2*i by omega]
    rw [sum_congr rfl eq',hbonus,show k+1+1 = k+2 by omega]
    ac_rfl

theorem Y_zero (b : Bool) (x : K) : Y b x 0 = if b then 0 else 1 := by
  cases b <;> simp [Y_eq,W,wt,mark,lastUp,firstUp,deficit]

/-- Marked recurrence, equation (4) with x in place of exp(s). -/
theorem marked_rec (b : Bool) (x : K) (m : Nat) :
    Y b x (m+1) = (bonus (m+1) : K) + x *
      ∑ i ∈ range (m/2+1), ((m-i).choose i:K) * Y b x (m-2*i) := by
  have h := G_formula b x m 0
  have hg : G b x (m+1) 0 = Y b x (m+1) := by simp [G,Y_eq]
  rw [hg] at h
  rw [h,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [zero_add,add_zero]
  ac_rfl

#print axioms Y_zero
#print axioms marked_rec
end Class10

/- Transfer -/
/- Pointwise and uniform transfer from the deficit to consecutive 321s.
   The finite bound is unconditional. The scaled limit theorem explicitly
   takes two analytic estimates as hypotheses. -/
namespace Class10
open Finset Filter
set_option maxHeartbeats 1600000

def downEnd (v : List Nat) := if lastUp v = 0 then 1 else 0

theorem end_count (m : Nat) :
    ∑ v ∈ family (m+2), downEnd v = total (m+1) := by
  rw [rc_sum]
  have h : ∑ v ∈ W (m+2), downEnd (rc (m+2) v) =
      ∑ v ∈ W (m+2), if firstUp v = 0 then 1 else 0 := by
    apply sum_congr rfl
    intro v hv
    have hp := ((mem_W _ _).mp hv).1
    simp only [downEnd,rc_last v (fun k => (hp.2 k).mp)]
  rw [h,split_sum]
  have h₁ : ∀ v ∈ W (m+1), (if firstUp ((m+1)::v) = 0 then 1 else 0) = (1:Nat) := by
    intro v hv
    have hp := ((mem_W _ _).mp hv).1
    cases v with
    | nil => rfl
    | cons a xs =>
      have ha := (hp.2 a).mp (by simp)
      simp [firstUp,show ¬ m+1 < a by omega]
  have h₂ : ∀ v ∈ W m, (∑ z ∈ range (v.headD 0 + 1),
      if firstUp (pair m z v) = 0 then 1 else 0) = (0:Nat) := by
    intro v hv
    have hm := head_le ((mem_W _ _).mp hv).1
    apply sum_eq_zero
    intro z hz
    rw [mem_range] at hz
    simp [pair,firstUp,show z < m+1 by omega]
  rw [sum_congr rfl h₁,sum_eq_zero h₂,total_eq]
  simp [count,mark]

def observation (k : Nat) (v : List Nat) := if triples v = k then 1 else 0

/-- Same parity: deficit k and first step up.
    Other parity: deficit k+1 and first step down. -/
def prediction (n k : Nat) (v : List Nat) :=
  if k % 2 = n % 2 then
    if deficit v = k ∧ firstUp v = 1 then 1 else 0
  else
    if deficit v = k+1 ∧ firstUp v = 0 then 1 else 0

def hist (n k : Nat) := ∑ v ∈ family n, observation k v
def model (n k : Nat) := ∑ v ∈ family n, prediction n k v

theorem pointwise (m k : Nat) (v : List Nat) (hv : v ∈ family (m+2)) :
    observation k v ≤ prediction (m+2) k v + downEnd v ∧
    prediction (m+2) k v ≤ observation k v + downEnd v := by
  obtain ⟨hp,hl⟩ := (family_spec _ _).mp hv
  have hlen := perm_len (perm_iff.mpr hp)
  have hd := deficit_calc v hl
  match v with
  | [] | [_] => simp at hlen
  | a::b::xs =>
    have ht := identity a b xs hl
    obtain ⟨hf,hj⟩ := flags a b xs
    by_cases e : lastUp (a::b::xs) = 0
    · simp only [observation,prediction,downEnd,e,if_true]
      split_ifs <;> omega
    · have un : lastUp (a::b::xs) = 1 := by omega
      have eq : observation k (a::b::xs) = prediction (m+2) k (a::b::xs) := by
        unfold observation prediction
        split_ifs <;> omega
      rw [eq]
      omega

theorem histogram_bound (m k : Nat) :
    hist (m+2) k ≤ model (m+2) k + total (m+1) ∧
    model (m+2) k ≤ hist (m+2) k + total (m+1) := by
  unfold hist model
  rw [← end_count,← sum_add_distrib,← sum_add_distrib]
  constructor
  · exact sum_le_sum fun v hv => (pointwise m k v hv).1
  · exact sum_le_sum fun v hv => (pointwise m k v hv).2

noncomputable def obsP (n k : Nat) : ℝ := (hist n k : ℝ) / X n
noncomputable def predP (n k : Nat) : ℝ := (model n k : ℝ) / X n

theorem point_mass_bound (n k : Nat) (hn : 2 ≤ n) :
    |obsP n k - predP n k| ≤ X (n-1) / X n := by
  have h := histogram_bound (n-2) k
  rw [show n-2+2=n by omega,show n-2+1=n-1 by omega] at h
  have h₁ : (hist n k : ℝ) ≤ model n k + (total (n-1):ℝ) := by exact_mod_cast h.1
  have h₂ : (model n k : ℝ) ≤ hist n k + (total (n-1):ℝ) := by exact_mod_cast h.2
  rw [obsP,predP,← sub_div,abs_div,abs_of_pos (xpos n)]
  apply div_le_div_of_nonneg_right _ (xpos n).le
  unfold X
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

/-- Transfer a uniform scaled estimate on all nonnegative lattice sites.
    No particular Gaussian approximation or scaled decay is postulated
    elsewhere in this development. -/
theorem uniform_transfer (s : Nat → ℝ) (target : Nat → Nat → ℝ)
    (small : Tendsto (fun n => |s n| * (X (n-1) / X n)) atTop (nhds 0))
    (approx : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ k, |s n * predP n k - target n k| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k, |s n * obsP n k - target n k| < ε := by
  intro ε he
  have hhalf := half_pos he
  filter_upwards [eventually_ge_atTop 2,small.eventually (gt_mem_nhds hhalf),
    approx _ hhalf] with n hn hs ha
  intro k
  have hl : |s n * obsP n k - s n * predP n k| < ε/2 := by
    rw [← mul_sub,abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (point_mass_bound n k hn) (abs_nonneg _)) hs
  linarith [abs_sub_le (s n * obsP n k) (s n * predP n k) (target n k),ha k]

#print axioms end_count
#print axioms point_mass_bound
#print axioms uniform_transfer
end Class10

/- AnalysisChecks -/
/- Local analytic lemmas in the Class 10 argument. This file does not claim
   the full normal limit or Fourier inversion for the permutation model. -/
noncomputable section
namespace Class10Analysis
open Finset
set_option maxHeartbeats 1600000

def mass (x : ℝ) (i : Nat) : ℝ :=
  Real.exp (-x) * (x^i / i.factorial)

theorem mass_sum (x : ℝ) : HasSum (mass x) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ℝ x).mul_left (Real.exp (-x))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  exact h

theorem mass_shift (x : ℝ) (i : Nat) :
    mass x (i+1) * ((i:ℝ)+1) = x * mass x i := by
  unfold mass
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hi : (0:ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  field_simp
  ring

theorem moment1 (x : ℝ) :
    HasSum (fun i : Nat => mass x i * (i:ℝ)) x := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [Nat.cast_add,Nat.cast_one,mass_shift,sum_range_one,Nat.cast_zero,
    mul_zero,sub_zero,mul_one] using
    (show HasSum (fun i : Nat => mass x (i+1) * ((i:ℝ)+1)) (x*1) from
      ((mass_sum x).mul_left x).congr_fun (mass_shift x))

theorem moment2 (x : ℝ) :
    HasSum (fun i : Nat => mass x i * (i:ℝ)^2) (x*x+x) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
  have h := ((moment1 x).add (mass_sum x)).mul_left x
  rw [mul_add x x 1, mul_one] at h
  apply h.congr_fun
  intro i
  push_cast
  rw [sq, ← mul_assoc, mass_shift]
  ring

def derivative (w : ℝ) : ℝ := -w / 8 - 1 / 4 - 1 / (2 * (1+w))

/-- The coefficient of 1/m in the one-step expansion of the note. -/
def correction (w : ℝ) (i : Nat) : ℝ :=
  -(3*(i:ℝ)^2+i)/2 + (2*(i:ℝ)+1)^2*w/(4*(1+w))
    - (2*(i:ℝ)+1)*w/(1+w)*derivative w

/-- Genuine infinite sum, including proof of convergence. -/
theorem poisson_cancellation (w : ℝ) (hw : 0 ≤ w) :
    HasSum (fun i : Nat => mass (w/2) i * correction w i) 0 := by
  let a : ℝ := -3/2 + w/(1+w)
  let b : ℝ := -1/2 + w/(1+w) - 2*w/(1+w)*derivative w
  let c : ℝ := w/(4*(1+w)) - w/(1+w)*derivative w
  have h := (((moment2 (w/2)).mul_right a).add ((moment1 (w/2)).mul_right b)).add
    ((mass_sum (w/2)).mul_right c)
  have hw' : 1+w ≠ 0 := by positivity
  have e : (w/2*(w/2)+w/2)*a + w/2*b + 1*c = 0 := by
    dsimp [a,b,c,derivative]
    field_simp
    ring
  rw [e] at h
  apply h.congr_fun
  intro i
  dsimp [a,b,c,correction]
  field_simp
  ring

#print axioms poisson_cancellation

def wave (t : ℝ) : ℂ := Complex.exp ((t : ℂ)*Complex.I)

theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem wave_sum (t : ℝ) : wave (-t) + wave t = ((2 * Real.cos t : ℝ) : ℂ) := by
  unfold wave
  push_cast
  rw [add_comm, Complex.two_cos]

theorem rotate (p q t : ℝ) :
    ‖(p:ℂ) + wave (2*t) * q‖ = ‖wave (-t)*p + wave t*q‖ := by
  have h (a b : ℝ) : wave (a+b) = wave a * wave b := by
    unfold wave
    rw [Complex.ofReal_add,add_mul,Complex.exp_add]
  have hid : wave (-t)*((p:ℂ) + wave (2*t)*q) = wave (-t)*p + wave t*q := by
    rw [mul_add,← mul_assoc,← h, show -t+2*t=t by ring]
  rw [← hid,norm_mul,wave_norm,one_mul]

theorem element_bound (p q t : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ‖(p:ℂ) + wave (2*t)*q‖ ≤ p+q-(2-2*|Real.cos t|)*min p q := by
  let r := min p q
  have hr : 0 ≤ r := le_min hp hq
  have hp' : 0 ≤ p-r := sub_nonneg.mpr (min_le_left _ _)
  have hq' : 0 ≤ q-r := sub_nonneg.mpr (min_le_right _ _)
  have eq : wave (-t)*(p:ℂ) + wave t*q =
      (wave (-t)*↑(p-r) + wave t*↑(q-r)) + (wave (-t)+wave t)*↑r := by
    push_cast
    ring
  rw [rotate,eq,wave_sum]
  apply (norm_add_le _ _).trans
  apply (add_le_add_right (norm_add_le _ _) _).trans
  rw [norm_mul,norm_mul,norm_mul,wave_norm,wave_norm,Complex.norm_real,
      Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp',
      abs_of_nonneg hq',abs_of_nonneg hr,abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  dsimp [r]
  linarith

/-- Phase contraction for any two finite probability distributions with
    overlapping mass at least one half. The overlap is an assumption. -/
theorem fourier_overlap {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (t : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (sp : ∑ i ∈ s, p i = 1) (sq' : ∑ i ∈ s, q i = 1)
    (overlap : 1/2 ≤ ∑ i ∈ s, min (p i) (q i)) :
    (∑ i ∈ s, ‖(p i:ℂ) + wave (2*t)*q i‖)/2 ≤ 1-(Real.sin t)^2/4 := by
  have hh := sum_le_sum (s:=s) (fun i hi => element_bound (p i) (q i) t (hp i hi) (hq i hi))
  rw [sum_sub_distrib, sum_add_distrib, sp, sq', ← mul_sum] at hh
  have o := mul_le_mul_of_nonneg_left overlap
    (show 0 ≤ 2-2*|Real.cos t| by linarith [Real.abs_cos_le_one t])
  have trig : 2*|Real.cos t| ≤ 2-(Real.sin t)^2 := by
    linarith [sq_nonneg (1-|Real.cos t|), sq_abs (Real.cos t), Real.cos_sq_add_sin_sq t]
  linarith

#print axioms fourier_overlap
end Class10Analysis

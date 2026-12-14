import Mathlib

namespace P87

def check {Idx : Type} (mat : Idx → Idx → ℤ) (prev : ℤ) : List Idx → Bool
  | [] => true
  | idx :: tail =>
    let pivot := mat idx idx
    let diff := fun row col => pivot * mat row col - mat row idx * mat idx col
    let next := fun row col => diff row col / prev
    tail.all (fun col => mat idx col == mat col idx) &&
      (if pivot = 0 then tail.all (fun col => mat idx col == 0) && check mat prev tail
       else decide (pivot > 0) && tail.all (fun row => tail.all fun col =>
         next row col * prev == diff row col) && check next pivot tail)

abbrev Quad := Fin 5 × Fin 5 × Fin 5 × Fin 5
def grade (row : Quad) : ℕ := row.1.val + row.2.1.val + row.2.2.1.val + row.2.2.2.val
def mult (idx : Fin 5) := Nat.choose 4 idx.val
def volume (row : Quad) := mult row.1 * mult row.2.1 * mult row.2.2.1 * mult row.2.2.2
def rate (left right : Fin 5) : ℤ :=
  ↑(280 / Nat.choose 8 (left.val + right.val) * (mult left * mult right) : ℕ)
def middle (row col : Quad) : ℤ :=
  if row.1 = col.1 ∧ row.2.2.2 = col.2.2.2 then rate col.2.1 col.2.2.1 else 0
def kernel (row col : Quad) : ℤ :=
  (if row.2.2 = col.2.2 then rate col.1 col.2.1 else 0) +
  middle row col +
  (if row.1 = col.1 ∧ row.2.1 = col.2.1 then rate col.2.2.1 col.2.2.2 else 0)

def block (num : ℕ) := ((List.finRange 5).flatMap fun first =>
  (List.finRange 5).flatMap fun second => (List.finRange 5).flatMap fun third =>
  (List.finRange 5).map fun last => (first, second, third, last)).filter fun row => grade row == num

def square (rows : List Quad) (row col : Quad) : ℤ :=
  volume row * (((rows.filter fun mid => kernel row mid != 0).map fun mid =>
    kernel row mid * kernel mid col).sum - 175 * kernel row col + 140 * middle row col)

def certify (num : ℕ) := check (square (block num)) 1 (block num)
end P87

import P87.Checker
namespace P87
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000
def biased {Idx : Type} (mat : Idx → Idx → ℕ) (prev : ℕ) : List Idx → Bool
  | [] => true
  | idx :: tail =>
    let offset := 4294967296 * prev
    let pivot := mat idx idx - offset
    let plus := fun row col => pivot * mat row col + offset * (mat row idx + mat idx col)
    let minus := fun row col => mat row idx * mat idx col + offset * offset
    let next := fun row col => (plus row col - minus row col) / prev
    tail.all (fun col => mat idx col == mat col idx) &&
      (if mat idx idx = offset then tail.all (fun col => mat idx col == offset) && biased mat prev tail
       else decide (offset < mat idx idx) && tail.all (fun row => tail.all fun col =>
         next row col * prev + minus row col == plus row col) && biased next pivot tail)
def runBlock (num : ℕ) :=
  let rows := block num
  rows.all (fun row => rows.all fun col => decide (0 ≤ square rows row col)) &&
  biased (fun row col => (square rows row col).toNat + 4294967296) 1 rows
end P87

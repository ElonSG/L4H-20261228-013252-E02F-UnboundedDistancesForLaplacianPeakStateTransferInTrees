use std::collections::VecDeque;

fn attach_leaves(graph: &mut Vec<Vec<usize>>, parent: usize, count: usize) -> usize {
    let first_child = graph.len();
    for child in first_child..first_child + count {
        graph[parent].push(child);
        graph.push(vec![parent]);
    }
    first_child
}

fn distances(graph: &[Vec<usize>], source: usize) -> Vec<usize> {
    let mut distances = vec![usize::MAX; graph.len()];
    let mut queue = VecDeque::from([source]);
    distances[source] = 0;
    while let Some(vertex) = queue.pop_front() {
        for &neighbor in &graph[vertex] {
            if distances[neighbor] == usize::MAX {
                distances[neighbor] = distances[vertex] + 1;
                queue.push_back(neighbor);
            }
        }
    }
    distances
}

fn laplacian_column_moments(graph: &[Vec<usize>], source: usize, target: usize) -> Vec<i64> {
    let mut column = vec![0; graph.len()];
    column[source] = 1;
    let mut moments = vec![column[target]];
    for _ in 0..7 {
        column = graph
            .iter()
            .enumerate()
            .map(|(vertex, neighbors)| {
                neighbors.len() as i64 * column[vertex]
                    - neighbors
                        .iter()
                        .map(|&neighbor| column[neighbor])
                        .sum::<i64>()
            })
            .collect();
        moments.push(column[target]);
    }
    moments
}

fn moments_from_poles(poles: [i64; 5]) -> Vec<i64> {
    let mut coefficients = [1, -1, 0, 0];
    for pole in poles {
        for order in 1..coefficients.len() {
            coefficients[order] += pole * coefficients[order - 1];
        }
    }
    [0, 0, 0, 0].into_iter().chain(coefficients).collect()
}

fn main() {
    let mut graph = vec![vec![1], vec![0, 2], vec![1, 3], vec![2, 4], vec![3]];
    let first_leaf = attach_leaves(&mut graph, 0, 2);
    for (parent, leaves) in [1, 4, 3, 5].into_iter().enumerate() {
        attach_leaves(&mut graph, parent + 1, leaves);
    }
    let first_grandchild = attach_leaves(&mut graph, first_leaf, 74);
    let first_terminal = attach_leaves(&mut graph, first_grandchild, 1105);
    attach_leaves(&mut graph, first_terminal, 1);

    let n = graph.len();
    let from_zero = distances(&graph, 0);
    assert!(from_zero.iter().all(|&distance| distance != usize::MAX));
    assert_eq!(graph.iter().map(Vec::len).sum::<usize>(), 2 * (n - 1));
    let even_class = from_zero
        .iter()
        .filter(|&&distance| distance % 2 == 0)
        .count();
    let wiener: usize = (0..n)
        .map(|vertex| {
            distances(&graph, vertex)
                .into_iter()
                .skip(vertex + 1)
                .sum::<usize>()
        })
        .sum();
    let poles: [i64; 5] = [2, 3, 4, 5, 10];
    let actual = laplacian_column_moments(&graph, 0, 4);
    let required = moments_from_poles(poles);

    assert_eq!(n, poles.into_iter().product::<i64>() as usize);
    assert_eq!(actual, required);
    assert_eq!(wiener, 1_613_944);
    assert_eq!(wiener % 8, 0);
    println!(
        "order = {n}, distance = {}, bipartition = ({even_class}, {})",
        from_zero[4],
        n - even_class
    );
    println!("Wiener index from all unordered pairs = {wiener}");
    println!("moments from direct Laplacian multiplication: {actual:?}");
    println!("moments from the hypothetical reduced resolvent: {required:?}");
}

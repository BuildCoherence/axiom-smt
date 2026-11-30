use super::*;

#[test]
fn modular_multiply_preserves_full_product_low_edges() {
    for width in [1, 2, 3, 4, 8, 16, 33, 65] {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).unwrap();
        let b = input_word(&mut aig, width).unwrap();
        let full = full_multiply(&mut aig, &a, &b).unwrap();
        let product = multiply(&mut aig, &a, &b).unwrap();
        assert_eq!(product.width(), width);
        for bit in 0..width as usize {
            assert_eq!(product.bit(bit), full.bit(bit), "width={width} bit={bit}");
        }
    }
}

#[test]
fn modular_multiply_does_not_build_high_product_columns() {
    let width = 33;
    let mut full_aig = Aig::new();
    let a = input_word(&mut full_aig, width).unwrap();
    let b = input_word(&mut full_aig, width).unwrap();
    full_multiply(&mut full_aig, &a, &b).unwrap();

    let mut aig = Aig::new();
    let a = input_word(&mut aig, width).unwrap();
    let b = input_word(&mut aig, width).unwrap();
    multiply(&mut aig, &a, &b).unwrap();
    println!(
        "width={width} modular_nodes={} full_nodes={}",
        aig.node_count(),
        full_aig.node_count()
    );
    assert!(aig.node_count() < full_aig.node_count());
}

//! With the feature `gpu`, compiles `gpu/pages.cu` and `gpu/vmid.cu` with nvcc and links the CUDA runtime.
//! Settings: CUDA_HOME (default /usr/local/cuda-11.3), NVCC_CCBIN (default g++-9),
//! CUDA_ARCH (default sm_75, for the RTX 2070 SUPER).

use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=gpu/pages.cu");
    println!("cargo:rerun-if-changed=gpu/vmid.cu");
    println!("cargo:rerun-if-changed=build.rs");
    if env::var_os("CARGO_FEATURE_GPU").is_none() {
        return;
    }
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let cuda = env::var("CUDA_HOME").unwrap_or_else(|_| "/usr/local/cuda-11.3".into());
    let ccbin = env::var("NVCC_CCBIN").unwrap_or_else(|_| "g++-9".into());
    let arch = env::var("CUDA_ARCH").unwrap_or_else(|_| "sm_75".into());
    let mut objs = Vec::new();
    for name in ["pages", "vmid"] {
        let obj = out.join(format!("{name}.o"));
        let ok = Command::new(format!("{cuda}/bin/nvcc"))
            .args(["-O3", &format!("-arch={arch}"), "-ccbin", &ccbin, "-Xcompiler", "-fPIC", "-c", &format!("gpu/{name}.cu"), "-o"])
            .arg(&obj)
            .status()
            .expect("could not run nvcc")
            .success();
        assert!(ok, "nvcc failed on gpu/{name}.cu");
        objs.push(obj);
    }
    let lib = out.join("libprojgpu.a");
    let _ = std::fs::remove_file(&lib);
    let ok = Command::new("ar").arg("crs").arg(&lib).args(&objs).status().unwrap().success();
    assert!(ok, "ar failed");
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=projgpu");
    println!("cargo:rustc-link-search=native={cuda}/lib64");
    println!("cargo:rustc-link-lib=dylib=cudart");
    println!("cargo:rustc-link-lib=dylib=stdc++");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{cuda}/lib64");
}

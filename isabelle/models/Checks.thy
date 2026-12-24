(* The list of checks the glue can call, by name. A name that is not in the list is rejected.
   What an accepted check means is the soundness theorem of its model (e.g. Timer.sep_sound). *)

theory Checks
  imports Timer Dma Irq Lifecycle Joining PodGroups DynVm DynVmSlot DynVmGroupSlot Proxy SrIov Vmid
begin

type_synonym check1 = "nat \<Rightarrow> nat \<Rightarrow> integer list \<Rightarrow> bool"
type_synonym check2 = "nat \<Rightarrow> nat \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool"

definition checks1 :: "(String.literal \<times> check1) list" where
  "checks1 = [
    (STR ''lifecycle/spec'', Lifecycle.inv Lifecycle.spec Lifecycle.spec_ok),
    (STR ''lifecycle/old_o5'', Lifecycle.inv Lifecycle.old_spec Lifecycle.old_o5_ok),
    (STR ''lifecycle/used_check_exec_only'', Lifecycle.inv (Lifecycle.spec\<lparr>Lifecycle.used_check_exec_only := True\<rparr>) Lifecycle.spec_ok),
    (STR ''lifecycle/no_version_check'', Lifecycle.inv (Lifecycle.spec\<lparr>Lifecycle.version_check := False\<rparr>) Lifecycle.spec_ok),
    (STR ''lifecycle/cache'', Lifecycle.inv (Lifecycle.spec\<lparr>Lifecycle.fresh_read := False\<rparr>) Lifecycle.spec_ok),
    (STR ''joining/spec'', Joining.inv Joining.spec Joining.spec_ok),
    (STR ''joining/old_o9'', Joining.inv Joining.old_spec Joining.old_ok),
    (STR ''joining/no_used_check'', Joining.inv (Joining.spec\<lparr>Joining.used_check := False\<rparr>) Joining.spec_ok),
    (STR ''joining/cache'', Joining.inv (Joining.spec\<lparr>Joining.fresh_read := False\<rparr>) Joining.spec_ok),
    (STR ''groups/spec'', PodGroups.inv PodGroups.spec),
    (STR ''groups/with_add'', PodGroups.inv PodGroups.with_add),
    (STR ''dynvm/structure'', DynVm.inv DynVm.correct),
    (STR ''dynvm-slot/owner'', DynVmSlot.linv 0),
    (STR ''dynvm-slot/n'', DynVmSlot.linv 1),
    (STR ''dynvm-slot/c'', DynVmSlot.linv 2),
    (STR ''dynvm-gslot/group'', DynVmGroupSlot.ginv 0),
    (STR ''dynvm-gslot/c'', DynVmGroupSlot.ginv 2),
    (STR ''sriov/structure'', SrIov.inv SrIov.correct),
    (STR ''vmid/fixed'', Vmid.inv Vmid.fixed_r)]"

definition checks2 :: "(String.literal \<times> check2) list" where
  "checks2 = [
    (STR ''timer/sep/A'', Timer.sep True Timer.PA),
    (STR ''timer/sep/B'', Timer.sep True Timer.PB),
    (STR ''timer/sep/Scheduler'', Timer.sep True Timer.Sched),
    (STR ''dma/sep/Pod'', Dma.sep True Dma.Pod),
    (STR ''dma/sep/Driver'', Dma.sep True Dma.Driver),
    (STR ''irq/sep/Vm(0)'', Irq.sep Irq.all_rules (Irq.Vm 0)),
    (STR ''irq/sep/Vm(1)'', Irq.sep Irq.all_rules (Irq.Vm 1)),
    (STR ''irq/sep/Vm(2)'', Irq.sep Irq.all_rules (Irq.Vm 2)),
    (STR ''irq/sep/Scheduler'', Irq.sep Irq.all_rules Irq.Scheduler),
    (STR ''irq/sep/Clock'', Irq.sep Irq.all_rules Irq.Clock),
    (STR ''dynvm/sep/X'', DynVm.sep DynVm.correct DynVm.X),
    (STR ''dynvm-norevoke/sep/X'', DynVm.sep (DynVm.correct\<lparr>DynVm.revoke_on_shrink := False\<rparr>) DynVm.X),
    (STR ''dynvm/sep/Y'', DynVm.sep DynVm.correct DynVm.Y),
    (STR ''dynvm-norevoke/sep/Y'', DynVm.sep (DynVm.correct\<lparr>DynVm.revoke_on_shrink := False\<rparr>) DynVm.Y),
    (STR ''dynvm/sep/N'', DynVm.sep DynVm.correct DynVm.N),
    (STR ''dynvm-norevoke/sep/N'', DynVm.sep (DynVm.correct\<lparr>DynVm.revoke_on_shrink := False\<rparr>) DynVm.N),
    (STR ''dynvm/sep/C'', DynVm.sep DynVm.correct DynVm.C),
    (STR ''dynvm-norevoke/sep/C'', DynVm.sep (DynVm.correct\<lparr>DynVm.revoke_on_shrink := False\<rparr>) DynVm.C),
    (STR ''dynvm/secret'', DynVm.sec DynVm.correct),
    (STR ''proxy/senders'', Proxy.senders Proxy.fresh_pseudonyms),
    (STR ''proxy/secret'', Proxy.sec (Proxy.fresh_pseudonyms\<lparr>Proxy.nvalues := 2\<rparr>)),
    (STR ''proxy-fixed-rate/sep/X'', Proxy.sep Proxy.fixed_rate_r Proxy.X),
    (STR ''proxy-fixed-rate/sep/Y'', Proxy.sep Proxy.fixed_rate_r Proxy.Y),
    (STR ''proxy-fixed-rate/sep/Z'', Proxy.sep Proxy.fixed_rate_r Proxy.Z),
    (STR ''proxy-fixed-rate/sep/N'', Proxy.sep Proxy.fixed_rate_r Proxy.N),
    (STR ''proxy-fixed-rate/sep/P'', Proxy.sep Proxy.fixed_rate_r Proxy.P),
    (STR ''sriov/secret'', SrIov.sec SrIov.correct),
    (STR ''sriov-nobind/secret'', SrIov.sec (SrIov.correct\<lparr>SrIov.check_bind := False\<rparr>)),
    (STR ''sriov/sep/X'', SrIov.sep SrIov.correct SrIov.X),
    (STR ''sriov-nocrypto/sep/X'', SrIov.sep (SrIov.correct\<lparr>SrIov.inline_crypto := False\<rparr>) SrIov.X),
    (STR ''sriov/sep/Y'', SrIov.sep SrIov.correct SrIov.Y),
    (STR ''sriov-nocrypto/sep/Y'', SrIov.sep (SrIov.correct\<lparr>SrIov.inline_crypto := False\<rparr>) SrIov.Y),
    (STR ''sriov/sep/N'', SrIov.sep SrIov.correct SrIov.N),
    (STR ''sriov-nocrypto/sep/N'', SrIov.sep (SrIov.correct\<lparr>SrIov.inline_crypto := False\<rparr>) SrIov.N),
    (STR ''sriov/sep/C'', SrIov.sep SrIov.correct SrIov.C),
    (STR ''sriov-nocrypto/sep/C'', SrIov.sep (SrIov.correct\<lparr>SrIov.inline_crypto := False\<rparr>) SrIov.C)]"

definition check1 :: "String.literal \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer list \<Rightarrow> bool" where
  "check1 name n i ks = (case map_of checks1 name of None \<Rightarrow> False
     | Some f \<Rightarrow> 0 < n \<and> f (nat_of_integer n) (nat_of_integer i) ks)"

definition check2 :: "String.literal \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> (integer \<times> integer) list \<Rightarrow> bool" where
  "check2 name n i ks = (case map_of checks2 name of None \<Rightarrow> False
     | Some f \<Rightarrow> 0 < n \<and> f (nat_of_integer n) (nat_of_integer i) ks)"

export_code check1 check2 Vmid.succ_keys in SML module_name Checks file_prefix checks

end

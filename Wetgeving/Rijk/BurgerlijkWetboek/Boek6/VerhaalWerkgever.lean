import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schadevergoeding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ZiekteEnOntslag

/-!
# Burgerlijk Wetboek Boek 6: loondoorbetaling na letsel (art. 6:107a)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Bedragen in centen. De aanspraak op loon bij ziekte (art. 7:629 lid 1) staat in `Boek7/ArbeidZiekteloon.lean`; `Ziekteverzuim.loonschade` rekent haar uit en vult `Loonschade`.
Leeskeuze, zoals bij art. 6:100 en 6:101: eerst gaat het loon van de schade af, dan volgt de verdeling naar eigen schuld. De wet zegt in lid 1 alleen dat de rechter met het loon "rekening" houdt.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De loonschade van een gekwetste werknemer (art. 6:107a). -/
@[artikel "6:107a" 1, artikel "6:107a" 2]
structure Loonschade where
  /-- Het loon dat de gekwetste misloopt als niemand doorbetaalt en waarvoor een ander aansprakelijk is; eigen schuld is nog niet meegerekend. -/
  schade : Nat
  /-- Lid 1: het loon waarop hij aanspraak heeft (art. 7:629 lid 1 of de individuele of collectieve arbeidsovereenkomst). Zie `Ziekteverzuim.loonschade`. -/
  aanspraak : Nat
  /-- Lid 2: het loon dat de werkgever krachtens die plicht heeft betaald. -/
  betaald : Nat := aanspraak
  /-- De eigen schuld van de gekwetste (art. 6:101). -/
  eigenSchuld : EigenSchuld := {}
  /-- Het hoogste bedrag waarvoor de aansprakelijke voor deze schade kan worden aangesproken na elk ander verweer, zoals een wettelijk maximum (art. 6:110), matiging (art. 6:109), een beding of verjaring (dan 0); `none` als er geen is. Het geldt alleen voor het loon: verjaring moet bij `verhaal` ook in `verweerReintegratie`. -/
  maximum : Option Nat := none
  deriving DecidableEq, Repr

/-- Wat van een bedrag overblijft na het verweer van de aansprakelijke: eerst de verdeling naar eigen schuld (art. 6:101), dan het maximum, in de volgorde van `Schadebegroting.vergoeding`. -/
@[artikel "6:107a" 1, artikel "6:107a" 2]
def Loonschade.naVerweer (l : Loonschade) (bedrag : Nat) : Nat := art6_110_begrensd l.maximum (l.eigenSchuld.vergoeding bedrag)

/-- Een hoger bedrag geeft na het verweer nooit een lagere uitkomst. -/
theorem Loonschade.naVerweer_stijgt (l : Loonschade) (s t : Nat) (h : s ≤ t) : l.naVerweer s ≤ l.naVerweer t := by
  have h1 := l.eigenSchuld.vergoeding_stijgt s t false h
  unfold Loonschade.naVerweer art6_110_begrensd
  cases l.maximum with
  | none => exact h1
  | some m => simp only [Option.elim]; omega

/-- Art. 6:107a lid 2: "het bedrag, waarvoor de aansprakelijke persoon, bij het ontbreken van de loondoorbetalingsverplichting aansprakelijk zou zijn". -/
@[artikel "6:107a" 2]
def Loonschade.zonderDoorbetaling (l : Loonschade) : Nat := l.naVerweer l.schade

/-- Art. 6:107a lid 1: bij de vergoeding aan de gekwetste houdt de rechter rekening met zijn aanspraak op loon, ook als de werkgever nog niet betaalde. -/
@[artikel "6:107a" 1]
def Loonschade.voorGekwetste (l : Loonschade) : Nat := l.naVerweer (l.schade - l.aanspraak)

/-- Art. 6:107a lid 2: het loon dat de werkgever kan verhalen: "de door hem betaalde loon", maar hoogstens wat de aansprakelijke zonder loondoorbetaling had moeten betalen, min wat hij de gekwetste betaalt. -/
@[artikel "6:107a" 2]
def Loonschade.voorWerkgever (l : Loonschade) : Nat := min l.betaald (l.zonderDoorbetaling - l.voorGekwetste)

/-- **De loondoorbetaling maakt het voor de aansprakelijke nooit duurder.** Wat hij aan de gekwetste en de werkgever samen betaalt, is hoogstens wat hij de gekwetste anders had betaald. -/
theorem art6_107a_civielPlafond (l : Loonschade) : l.voorGekwetste + l.voorWerkgever ≤ l.zonderDoorbetaling := by
  have h : l.voorGekwetste ≤ l.zonderDoorbetaling := l.naVerweer_stijgt _ _ (Nat.sub_le _ _)
  unfold Loonschade.voorWerkgever; omega

/-- **Zonder eigen schuld of ander verweer wordt hij er ook niet beter van**: betaalde de werkgever al het loon waarop de gekwetste recht had, dan betaalt de aansprakelijke samen precies de schade. -/
theorem art6_107a_nietGoedkoper (s a : Nat) : let l : Loonschade := { schade := s, aanspraak := a }
    l.voorGekwetste + l.voorWerkgever = s := by
  simp [Loonschade.voorGekwetste, Loonschade.voorWerkgever, Loonschade.zonderDoorbetaling, Loonschade.naVerweer, art6_110_begrensd, EigenSchuld.vergoeding, EigenSchuld.kantBenadeelde]; omega

/-- **Bij half eigen schuld haalt de werkgever niet al zijn loon terug.** Loon € 2.000, geheel doorbetaald: € 1.000 voor de werkgever en niets meer voor de werknemer. Betaalt hij 70% van € 3.000, dan draagt de gekwetste de helft van het gat van € 900 en krijgt hij € 450;
voor de werkgever blijft € 1.050. Wie eerst deelt en dan het loon aftrekt, komt op niets voor de gekwetste. -/
theorem art6_107a_eigenSchuld : let half : EigenSchuld := { benadeelde := 1 }
    let l : Loonschade := { schade := 200000, aanspraak := 200000, eigenSchuld := half }
    let m : Loonschade := { schade := 300000, aanspraak := 210000, eigenSchuld := half }
    l.voorWerkgever = 100000 ∧ l.voorGekwetste = 0 ∧ m.voorGekwetste = 45000 ∧ m.voorWerkgever = 105000 ∧ half.vergoeding 300000 - 210000 = 0 := by decide

/-- **Een maximum of ander verweer geldt ook tegen de werkgever, en de gekwetste gaat voor.** Loon € 2.000, geheel doorbetaald, half eigen schuld en een maximum van € 600: € 600 voor de werkgever, niet € 1.000. Betaalt hij € 2.100 van € 3.000, dan krijgt de gekwetste € 450 en
de werkgever de resterende € 150. Is de vordering van de gekwetste verjaard, dan krijgt ook de werkgever niets. -/
theorem art6_107a_lid2_anderVerweer (s a b : Nat) (e : EigenSchuld) : let half : EigenSchuld := { benadeelde := 1 }
    let l : Loonschade := { schade := 200000, aanspraak := 200000, eigenSchuld := half, maximum := some 60000 }
    let m : Loonschade := { schade := 300000, aanspraak := 210000, eigenSchuld := half, maximum := some 60000 }
    l.voorWerkgever = 60000 ∧ l.voorGekwetste = 0 ∧ m.voorGekwetste = 45000 ∧ m.voorWerkgever = 15000 ∧ ({ m with maximum := some 30000 } : Loonschade).voorGekwetste = 30000 ∧
    (Loonschade.mk s a b e (some 0)).voorWerkgever = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  simp [Loonschade.voorWerkgever, Loonschade.zonderDoorbetaling, Loonschade.naVerweer, art6_110_begrensd]

/-- **Een werkgever die nog niets betaalde, kan nog niets verhalen**, maar de gekwetste moet zich zijn aanspraak op loon wel laten aftrekken. -/
theorem art6_107a_nogNietBetaald (s a : Nat) (e : EigenSchuld) : let l : Loonschade := { schade := s, aanspraak := a, betaald := 0, eigenSchuld := e }
    l.voorWerkgever = 0 ∧ l.voorGekwetste = e.vergoeding (s - a) := ⟨Nat.zero_min _, rfl⟩

/-- Wie de aansprakelijke is (art. 6:107a lid 4). -/
@[artikel "6:107a" 4]
inductive Schadeveroorzaker where
  | buitenstaander
  /-- Een werknemer. -/
  | werknemer (opzetOfBewusteRoekeloosheid : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:107a lid 2–4: wat de werkgever kan verhalen: het loon van lid 2 en de redelijke kosten van de re-integratie die art. 7:658a hem oplegt. Van een werknemer alleen bij opzet of bewuste roekeloosheid. Eigen schuld van de
gekwetste verlaagt ook die kosten (lid 3, tweede zin); `verweerReintegratie`: wat daarna nog afvalt door een ander verweer dat ook tegen de gekwetste had gewerkt. `maximum` geldt alleen voor het loon; raakt het
ook deze kosten, dan hoort dat deel in `verweerReintegratie`. -/
@[artikel "6:107a" 2, artikel "6:107a" 3, artikel "6:107a" 4]
def Loonschade.verhaal (l : Loonschade) (wie : Schadeveroorzaker) (z : Ziektegeval) (redelijkeKosten verweerReintegratie : Nat) : Nat := match wie with
  | .werknemer false => 0
  | _ => l.voorWerkgever + if z.taak.isEmpty then 0 else l.eigenSchuld.vergoeding redelijkeKosten - verweerReintegratie

/-- **Een collega die een ongeluk veroorzaakt, hoeft de baas het loon van de zieke niet te betalen**, tenzij hij het opzettelijk of bewust roekeloos deed. Een buitenstaander betaalt altijd. -/
theorem art6_107a_lid4_collega (l : Loonschade) (z : Ziektegeval) (k v : Nat) : l.verhaal (.werknemer false) z k v = 0 ∧ l.verhaal (.werknemer true) z k v = l.verhaal .buitenstaander z k v := ⟨rfl, rfl⟩

/-- **Kosten van re-integratie tellen alleen als de werkgever ze volgens art. 7:658a moest maken.** Is de werknemer niet verhinderd zijn eigen werk te doen, dan kan de werkgever alleen het loon verhalen. -/
theorem art6_107a_lid3_reintegratie (l : Loonschade) (k : Nat) : l.verhaal .buitenstaander { ziekVoorEigenWerk := true } k 0 = l.voorWerkgever + l.eigenSchuld.vergoeding k ∧
    l.verhaal .buitenstaander { ziekVoorEigenWerk := false } k 0 = l.voorWerkgever := by
  simp [Loonschade.verhaal, Ziektegeval.taak]

/-- **Eigen schuld van de werknemer telt ook bij de kosten van re-integratie.** Loon € 2.000 en kosten € 1.000, half eigen schuld: € 1.500. Slaagt daarnaast een ander verweer voor € 100, dan is het € 1.400. -/
theorem art6_107a_lid3_verweer : let l : Loonschade := { schade := 200000, aanspraak := 200000, eigenSchuld := { benadeelde := 1 } }
    l.verhaal .buitenstaander { ziekVoorEigenWerk := true } 100000 0 = 150000 ∧ l.verhaal .buitenstaander { ziekVoorEigenWerk := true } 100000 10000 = 140000 := by decide

end Wetgeving.BurgerlijkWetboek

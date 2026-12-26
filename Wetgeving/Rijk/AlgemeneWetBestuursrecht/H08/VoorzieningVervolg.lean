import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Behandeling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Bevoegdheid
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.VoorlopigeVoorziening

/-!
# Awb, titel 8.3, vervolg: verzoekschrift, verval, kortsluiting en wijziging

Bron: BWBR0005537, toestand 2026-12-17. Art. 8:81 lid 4, 8:82 lid 3, 5 en 6, 8:83 lid 2,
8:84 lid 4 en 5 en 8:85–8:87. De rest staat in `VoorlopigeVoorziening.lean`.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>
-/

namespace Wetgeving.Awb

/-- Art. 8:81 lid 4: het verzoekschrift voldoet aan art. 6:5, met een afschrift van het bezwaar- of beroepschrift als de
indiener zelf dat rechtsmiddel instelde. -/
@[artikel "8:81" 4]
def art8_81_lid4_inOrde (g : Art6_5_Geschrift) (zelfRechtsmiddelIngesteld afschriftBijgevoegd : Bool) : Bool :=
  g.voldoet .beroepBijBestuursrechter && (!zelfRechtsmiddelIngesteld || afschriftBijgevoegd)

/-- Art. 8:81 lid 4: overige overeenkomstige bepalingen. Een nieuw besluit loopt dus ook hier mee (art. 6:19). -/
@[artikel "8:81" 4]
def art8_81_lid4_bepalingen : List String := ["6:4 lid 3", "6:5", "6:6", "6:14", "6:15", "6:17", "6:19", "6:21"]

/-- Art. 8:82 lid 3 met 8:41 lid 6: niet-ontvankelijk als het griffierecht niet op tijd binnen is. `uiterlijk`: het
einde van de termijn van `art8_82_lid3_betaaltermijn`. `betalingsonmacht`: aannemelijk op die laatste dag. -/
@[artikel "8:82" 3]
def art8_82_lid3_nietOntvankelijk (uiterlijk : Dag) (bijgeschreven : Option Dag) (nietInVerzuim : Bool)
    (betalingsonmacht : Bool := false) : Bool :=
  !(bijgeschreven.any fun d => decide (d ≤ uiterlijk)) && !nietInVerzuim && !betalingsonmacht

/-- Wie het griffierecht van een voorlopige voorziening kan of moet teruggeven (art. 8:82 lid 4–6). -/
@[artikel "8:82" 5, artikel "8:82" 6]
inductive Voorzieninggriffierecht where
  /-- Lid 4: de griffier betaalt terug. -/
  | griffierBetaaltTerug
  /-- Lid 5: de uitspraak kan het bestuursorgaan laten vergoeden. -/
  | uitspraakKan
  /-- Lid 6: het bestuursorgaan kan vergoeden. -/
  | bestuursorgaanKan
  deriving DecidableEq, Repr

/-- Art. 8:82 lid 4–6: ook bij toewijzing is vergoeding geen automatisme, anders dan bij een gegrond beroep (art. 8:74).
-/
@[artikel "8:82" 4, artikel "8:82" 5, artikel "8:82" 6]
def voorzieninggriffierecht (ingetrokken : Option Intrekkingsreden) (schriftelijkGemeld : Bool) :
    Voorzieninggriffierecht :=
  match ingetrokken with
  | none => .uitspraakKan
  | some r => if art8_82_lid4_terugbetalen r schriftelijkGemeld then .griffierBetaaltTerug else .bestuursorgaanKan

/-- Art. 8:83 lid 2: loopt er administratief beroep, dan is ook het beroepsorgaan uitgenodigd en kan het de zaak
toelichten. -/
@[artikel "8:83" 2]
def art8_83_lid2_voldaan (h : Hoofdzaak) (beroepsorgaanUitgenodigd toelichtingMogelijk : Bool) : Bool :=
  h != .administratiefBeroep || (beroepsorgaanUitgenodigd && toelichtingMogelijk)

/-- Art. 8:84 lid 4: partijen krijgen onverwijld en kosteloos een afschrift. -/
@[artikel "8:84" 4]
def art8_84_lid4_voldaan (onverwijld kosteloos : Bool) : Bool := onverwijld && kosteloos

/-- Art. 8:84 lid 5: wat van de regels over de uitspraak ook hier geldt. Van art. 8:72 zijn dat de termijn voor een
nieuw besluit en de dwangsom. Art. 8:74 staat er niet bij. -/
@[artikel "8:84" 5]
def art8_84_lid5_bepalingen : List String :=
  ["8:67 lid 2–5", "8:68", "8:69", "8:72 lid 4, tweede zin, onder b", "8:72 lid 6", "8:75", "8:75a", "8:76",
    "8:77 lid 1 en 3", "8:78", "8:79 lid 2 en 3", "8:80"]

/-! ## Verval (art. 8:85) -/

/-- Een getroffen voorlopige voorziening. -/
@[artikel "8:85"]
structure Voorziening where
  /-- Lid 1: het tijdstip dat de voorzieningenrechter bepaalde. -/
  bepaald : Option Dag := none
  /-- Lid 2 onder a: de laatste dag van de beroepstermijn tegen de beslissing op bezwaar of administratief beroep, als
  er binnen die termijn geen beroep kwam. -/
  beroepstermijnOngebruiktTot : Option Dag := none
  /-- Lid 2 onder b: de dag waarop bezwaar of beroep is ingetrokken. -/
  ingetrokken : Option Dag := none
  /-- Lid 2 onder c: de dag waarop de bestuursrechter uitspraak deed. -/
  uitspraakHoofdzaak : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 8:85: de voorziening geldt nog op deze dag. Een later bepaald tijdstip kan de gronden van lid 2 niet opzij
zetten ("in ieder geval"). -/
@[artikel "8:85" 1, artikel "8:85" 2]
def Voorziening.geldt (v : Voorziening) (dag : Dag) : Bool :=
  v.bepaald.all (fun d => decide (dag < d)) && v.beroepstermijnOngebruiktTot.all (fun d => decide (dag ≤ d)) &&
    v.ingetrokken.all (fun d => decide (dag < d)) && v.uitspraakHoofdzaak.all (fun d => decide (dag < d))

/-- Na de uitspraak in de hoofdzaak geldt de voorziening nooit meer, wat er ook was bepaald. -/
theorem Voorziening.vervaltNaUitspraak (v : Voorziening) (u dag : Dag) (hu : v.uitspraakHoofdzaak = some u)
    (h : u ≤ dag) : v.geldt dag = false := by
  simp [Voorziening.geldt, hu, Nat.not_lt.mpr h]

/-! ## Onmiddellijke uitspraak in de hoofdzaak (art. 8:86) -/

/-- De omstandigheden voor kortsluiting (art. 8:86). -/
@[artikel "8:86"]
structure Kortsluiting where
  hoofdzaak : Hoofdzaak
  /-- Lid 1: na de zitting kan nader onderzoek redelijkerwijs niets bijdragen (oordeel). -/
  onderzoekVoegtNietsToe : Bool
  zittingGehouden : Bool
  /-- Lid 2: de rechter oordeelt in eerste en hoogste aanleg. -/
  eersteEnHoogsteAanleg : Bool := false
  toestemmingPartijen : Bool := false
  /-- Lid 3: partijen zijn in de uitnodiging op deze bevoegdheid gewezen, en zo nodig op de toestemming. -/
  gewezen : Bool
  deriving DecidableEq, Repr

/-- Art. 8:86: de voorzieningenrechter kan meteen in de hoofdzaak beslissen. -/
@[artikel "8:86" 1, artikel "8:86" 2, artikel "8:86" 3]
def Kortsluiting.mogelijk (k : Kortsluiting) : Bool :=
  k.hoofdzaak == .beroep && k.zittingGehouden && k.onderzoekVoegtNietsToe &&
    (!k.eersteEnHoogsteAanleg || k.toestemmingPartijen) && k.gewezen

/-- Zolang de zaak nog in bezwaar is, kan de voorzieningenrechter niet in de hoofdzaak beslissen. -/
theorem Kortsluiting.nietInBezwaar (k : Kortsluiting) (h : k.hoofdzaak = .bezwaar) : k.mogelijk = false := by
  cases k; subst h; rfl

/-! ## Opheffen en wijzigen (art. 8:87) -/

/-- Wie opheffing of wijziging vraagt (art. 8:87 lid 2). -/
@[artikel "8:87" 2]
inductive Wijzigingsverzoeker where
  /-- Wie ook om de voorziening zelf kon vragen (art. 8:81 lid 2 en 3). -/
  | verzoeker (v : Verzoeker)
  /-- Een belanghebbende die de voorziening rechtstreeks treft. -/
  | rechtstreeksGetroffene
  | bestuursorgaan
  | beroepsorgaan
  deriving DecidableEq, Repr

/-- Art. 8:87 lid 1 en 2: opheffen of wijzigen kan ambtshalve (`none`) of op verzoek. De extra verzoekers van lid 2 zijn
er alleen bij bezwaar of administratief beroep. In beroep is het bestuursorgaan al partij. -/
@[artikel "8:87" 1, artikel "8:87" 2]
def art8_87_kanWijzigen (h : Hoofdzaak) : Option Wijzigingsverzoeker → Bool
  | none => true
  | some (.verzoeker v) => art8_81_magVerzoeken h v
  | some .rechtstreeksGetroffene | some .bestuursorgaan | some .beroepsorgaan => h != .beroep

/-- Art. 8:87 lid 3: krijgt het bestuurs- of beroepsorgaan geheel of deels gelijk, dan kan de uitspraak bepalen dat de
griffier het griffierecht terugbetaalt. -/
@[artikel "8:87" 3]
def art8_87_lid3_kanTerugbetalen (w : Wijzigingsverzoeker) (toegewezen : Bool) : Bool :=
  (w == .bestuursorgaan || w == .beroepsorgaan) && toegewezen

end Wetgeving.Awb

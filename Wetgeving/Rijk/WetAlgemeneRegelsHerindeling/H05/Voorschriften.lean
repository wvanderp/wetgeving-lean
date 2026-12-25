import Wetgeving.Rijk.Gemeentewet.H15.Verordening
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H01.Begrippen

/-!
# Wet algemene regels herindeling, art. 28–35, 37–40: welke regels gelden er na de herindeling?

Bron: BWBR0003718, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0003718/2024-01-01>

`h` is steeds de datum van herindeling. Een voorschrift van de gemeente waar het gebied vandaan komt, heet hier oud; een voorschrift van de gemeente
die het gebied krijgt, heet ontvangend. Lezing van "gedurende twee jaren na die datum": van 1 januari tot en met 31 december twee jaar later.
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

/-! ## Gewone voorschriften (art. 28–30, 35 en 37) -/

/-- Art. 28 en 30: de eerste dag na de overgangstermijn van twee jaar. -/
@[artikel "28", artikel "30" 1]
def eindeOvergang (h : Datum) : Datum := h.plusJaren 2

/-- Art. 28 en 35: geldt een oud voorschrift nog in het overgegane gebied? `vervallenPer`: de dag waarop het bevoegde orgaan van de ontvangende
gemeente het vervallen heeft verklaard. -/
@[artikel "28", artikel "35"]
def art28_oudGeldt (h dag : Datum) (vervallenPer : Option Datum) : Bool :=
  decide (dag.nr < (eindeOvergang h).nr) && vervallenPer.all fun v => decide (dag.nr < v.nr)

/-- Art. 30 lid 1 en 35: geldt een voorschrift van de ontvangende gemeente al in het toegevoegde gebied? `geldendPer`: de dag waarop haar orgaan het
daar geldend heeft verklaard. -/
@[artikel "30" 1, artikel "35"]
def art30_ontvangendGeldt (h dag : Datum) (geldendPer : Option Datum) : Bool :=
  decide ((eindeOvergang h).nr ≤ dag.nr) || geldendPer.any fun g => decide (g.nr ≤ dag.nr)

/-- **Doet de gemeente niets, dan is er op elke dag precies één stel regels**: twee jaar het oude, daarna het ontvangende. Hetzelfde geldt als zij het
oude laat vervallen op de dag waarop zij het eigen voorschrift laat gelden. -/
theorem art28_30_sluitAan (h dag : Datum) (samen : Option Datum) :
    art30_ontvangendGeldt h dag samen = !art28_oudGeldt h dag samen := by
  unfold art30_ontvangendGeldt art28_oudGeldt
  generalize (eindeOvergang h).nr = e
  generalize dag.nr = d
  cases samen with
  | none => by_cases h1 : e ≤ d <;> simp [h1, Nat.not_lt.2, Nat.not_le.1]
  | some g =>
    by_cases h1 : e ≤ d <;> by_cases h2 : g.nr ≤ d <;> simp [h1, h2, Nat.not_lt.2, Nat.not_le.1]

/-- **Het zijn twee losse besluiten, en wie er één vergeet, krijgt een gat of een overlap.** Alleen vervallen verklaren laat het gebied zonder regel;
alleen het eigen voorschrift laten gelden geeft er twee. -/
theorem art28_30_besluitVergeten (h dag b : Datum) (hb : b.nr ≤ dag.nr) (hd : dag.nr < (eindeOvergang h).nr) :
    (art28_oudGeldt h dag (some b) = false ∧ art30_ontvangendGeldt h dag none = false) ∧
      (art28_oudGeldt h dag none = true ∧ art30_ontvangendGeldt h dag (some b) = true) := by
  simp [art28_oudGeldt, art30_ontvangendGeldt, hb, hd, Nat.not_le.2 hd]

/-- Art. 29 lid 1: een nieuwe gemeente kan een oud voorschrift voor haar hele gebied laten gelden, maar alleen vóór het einde van de termijn. -/
@[artikel "29" 1]
def art29_lid1_geldig (h besluit : Datum) : Bool := decide (besluit.nr < (eindeOvergang h).nr)

/-- Art. 28 en 29 bij een nieuwe gemeente: geldt een oud voorschrift op deze dag? `deelVanHerkomst`: de plek ligt in de oude gemeente die het voorschrift
maakte. `verklaard`: de dag van het besluit om het overal te laten gelden. -/
@[artikel "28", artikel "29" 1]
def nieuweGemeente_oudGeldt (h dag : Datum) (deelVanHerkomst : Bool) (verklaard : Option Datum) : Bool :=
  (deelVanHerkomst && art28_oudGeldt h dag none) || verklaard.any fun v => art29_lid1_geldig h v && decide (v.nr ≤ dag.nr)

/-- **Een nieuwe gemeente die twee jaar niets besluit, heeft daarna helemaal geen verordeningen meer.** Bij een bestaande gemeente nemen haar eigen regels
het over (art. 30); een nieuwe heeft die niet, en een besluit na de termijn komt te laat. -/
theorem nieuweGemeente_leeg (h dag : Datum) (deel : Bool) (v : Option Datum) (hd : (eindeOvergang h).nr ≤ dag.nr)
    (hv : v.all (fun x => decide ((eindeOvergang h).nr ≤ x.nr)) = true) : nieuweGemeente_oudGeldt h dag deel v = false := by
  have h1 : ¬ dag.nr < (eindeOvergang h).nr := Nat.not_lt.2 hd
  cases v with
  | none => simp [nieuweGemeente_oudGeldt, art28_oudGeldt, h1]
  | some x =>
    have h2 : ¬ x.nr < (eindeOvergang h).nr := Nat.not_lt.2 (of_decide_eq_true hv)
    simp [nieuweGemeente_oudGeldt, art28_oudGeldt, art29_lid1_geldig, h1, h2]

/-- Art. 37 en 38 lid 1: wie de bevoegdheden uit oude voorschriften uitoefent in toegevoegd gebied: de organen en ambtenaren van de ontvangende
gemeente of provincie. -/
@[artikel "37", artikel "38" 1]
def art37_uitvoerder {G : Type} (_oude ontvangende : G) : G := ontvangende

/-! ## Belastingen (art. 32, 33, 39 en 40) -/

/-- Art. 32 lid 1 en 3: van welke gemeente de belastingverordening geldt over een belastingjaar, voor gebied dat naar een bestaande gemeente gaat.
Beslissend is of het belastingjaar vóór de herindeling is aangevangen. -/
@[artikel "32" 1, artikel "32" 3]
def art32_verordeningVan {G : Type} (h beginBelastingjaar : Datum) (oude ontvangende : G) : G :=
  if beginBelastingjaar.nr < h.nr then oude else ontvangende

/-- Art. 39 lid 1 en 2 en 40: wie een belasting over dat jaar heft en int. `aangewezen`: de gemeente die de herindelingswet aanwijst als de oude
gemeente is opgeheven. -/
@[artikel "39" 1, artikel "39" 2, artikel "40"]
def art39_heffer {G : Type} (h beginBelastingjaar : Datum) (oude ontvangende : G) (aangewezen : Option G) : G :=
  if beginBelastingjaar.nr < h.nr then aangewezen.getD oude else ontvangende

/-- **Wie belasting heft, past zijn eigen verordening toe.** Zolang de oude gemeente bestaat, vallen art. 32 en 39 voor elk belastingjaar samen. -/
theorem art32_39_eigenVerordening {G : Type} (h b : Datum) (oude ontvangende : G) :
    art39_heffer h b oude ontvangende none = art32_verordeningVan h b oude ontvangende := rfl

/-- **Bij belastingen kijkt de oude gemeente terug; bij andere regels neemt de nieuwe het meteen over.** Over een ouder belastingjaar heft de oude
gemeente, terwijl een vergunning uit een even oude verordening van de ontvangende gemeente komt. -/
theorem art37_39_verschil {G : Type} (h b : Datum) (oude ontvangende : G) (hb : b.nr < h.nr) (hv : oude ≠ ontvangende) :
    art39_heffer h b oude ontvangende none ≠ art37_uitvoerder oude ontvangende := by
  simpa [art39_heffer, art37_uitvoerder, hb] using hv

/-- Art. 32 lid 2 en 3: tot wanneer de raad met terugwerkende kracht een belastingverordening kan vaststellen of aanpassen. -/
@[artikel "32" 2, artikel "32" 3]
def art32_besluitTot (h : Datum) : Option Dag := AlgemeneTermijnenwet.einddag h.nr (.maanden 3)

/-- Art. 32 lid 2 en 3 met art. 216 Gemeentewet: een verordening die terugwerkt tot de datum van herindeling. `nieuw`: het is een nieuwe gemeente; een
bestaande mag alleen aanpassen voor zover de herindeling dat noodzakelijk maakt. -/
@[artikel "32" 2, artikel "32" 3]
def art32_terugwerkend (nieuw noodzakelijk : Bool) (door : Gemeentewet.Orgaan) (h besluit : Datum) : Bool :=
  Gemeentewet.art216_geldig door true && (nieuw || noodzakelijk) && (art32_besluitTot h).any fun e => decide (besluit.nr ≤ e)

/-- **Een nieuwe gemeente heeft drie maanden om haar inkomsten over het eerste jaar te redden**, en alleen de raad kan dat. Bij een herindeling op
1 januari 2028 is 3 april de laatste dag, want 1 april valt op een zaterdag. -/
theorem art32_drieMaanden (n k : Bool) (h b : Datum) :
    art32_terugwerkend n k .college h b = false ∧
      art32_terugwerkend true false .raad ⟨2028, 1, 1⟩ ⟨2028, 4, 3⟩ = true ∧
      art32_terugwerkend true false .raad ⟨2028, 1, 1⟩ ⟨2028, 4, 4⟩ = false := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

/-- Art. 32 lid 1 en 4, 33 en 34: voor welke besluiten de tweejaarstermijn niet geldt. -/
@[artikel "32" 1, artikel "32" 4, artikel "33", artikel "34" 1, artikel "34" 2]
inductive Voorschriftsoort where
  | gewoon
  /-- Een belastingverordening, ook als zij nog niet in werking was (art. 33). -/
  | belastingverordening
  | baatbelasting
  /-- Omgevingsplan, omgevingsvisie en voorkeursrechtbeschikking. -/
  | omgevingsplanOfVisie
  | voorbereidingsbesluit
  deriving DecidableEq, Repr

/-- Art. 28, 32 en 34: tot welke dag een oud besluit in overgegaan gebied geldt als niemand iets doet. `none`: zonder einde. -/
@[artikel "28", artikel "32" 1, artikel "32" 4, artikel "33", artikel "34" 1, artikel "34" 2]
def Voorschriftsoort.geldtTot (h : Datum) : Voorschriftsoort → Option Datum
  | .gewoon => some (eindeOvergang h)
  | .belastingverordening => some h
  | .baatbelasting | .omgevingsplanOfVisie | .voorbereidingsbesluit => none

/-- Art. 34 lid 1: de raad stelt binnen vijf jaar één omgevingsplan en één omgevingsvisie vast. -/
@[artikel "34" 1]
def art34_uiterlijk (h : Datum) : Datum := h.plusJaren 5

/-- **Komt het ene omgevingsplan te laat, dan blijven de oude gewoon gelden.** De termijn van vijf jaar heeft geen gevolg voor hun rechtskracht. Een gewone
verordening is dan al drie jaar vervallen. -/
theorem art34_geenGevolg (j : Nat) :
    Voorschriftsoort.omgevingsplanOfVisie.geldtTot ⟨j, 1, 1⟩ = none ∧ art34_uiterlijk ⟨j, 1, 1⟩ = ⟨j + 5, 1, 1⟩ ∧
      Voorschriftsoort.gewoon.geldtTot ⟨j, 1, 1⟩ = some ⟨j + 2, 1, 1⟩ := by
  simp [Voorschriftsoort.geldtTot, art34_uiterlijk, eindeOvergang, Datum.plusJaren, Datum.plusMaanden, Kalender.maandLengte]

end Wetgeving.WetAlgemeneRegelsHerindeling

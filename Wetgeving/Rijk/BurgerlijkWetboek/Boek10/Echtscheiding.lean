import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Echtscheiding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Algemeen

/-!
# Burgerlijk Wetboek Boek 10, titel 3, afdeling 4: ontbinding van het huwelijk en scheiding van tafel en bed (art. 10:54 t/m 10:59)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Art. 10:54: de afdeling geeft mede uitvoering aan het Haags Echtscheidingsverdrag 1970 en het Verdrag van Luxemburg 1967. Die verdragen hebben
geen map; zij gaan volgens art. 10:1 voor. Oordelen als "behoorlijke rechtspleging", "werkelijke maatschappelijke band" en "kennelijk
onverenigbaar" zijn invoer.

Gekozen lezingen:
- Art. 10:56 lid 2: de gemeenschappelijke vreemde nationaliteit is een nationaliteit die beiden hebben en die niet de Nederlandse is. Of een
  van beiden daarnaast Nederlander is, noemt de wet niet. Andere lezing: de regel van art. 10:37 (precies een gedeelde) geldt ook hier.
- Art. 10:59 noemt alleen de ontbinding; een scheiding van tafel en bed weigert deze regel er niet op. Andere lezing: art. 10:59 geldt, als
  art. 10:57, ook voor de scheiding van tafel en bed.
- Art. 10:57 lid 2: "tijdens de buitenlandse procedure" ingestemd of na afloop berust; het ene of het andere is genoeg.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 10:54: een verdrag over de erkenning gaat voor de regels van deze afdeling (art. 10:1). `verdrag`: wat het verdrag over de erkenning
zegt, `none` als het niet van toepassing is. -/
@[artikel "10:54"]
def art10_54_uitvoering (verdrag : Option Bool) (afdeling : Bool) : Bool := art10_1_voorrang verdrag afdeling

/-- Het verdrag gaat voor, ook als de afdeling anders uitkomt. -/
theorem art10_54_verdragVoor : art10_54_uitvoering (some true) false = true ∧ art10_54_uitvoering (some false) true = false ∧
    art10_54_uitvoering none true = true := by decide

/-- Wie een ontbinding of scheiding uitspreekt. -/
inductive Scheidingsinstantie where
  | nederlandseRechter
  | buitenlandseRechterOfAutoriteit
  | andereInNederland
  deriving DecidableEq, Repr

/-- Art. 10:55: in Nederland spreekt uitsluitend de Nederlandse rechter de ontbinding of scheiding van tafel en bed uit. -/
@[artikel "10:55"]
def art10_55_magInNederland : Scheidingsinstantie → Bool
  | .nederlandseRechter => true
  | _ => false

/-- **Niemand anders dan de Nederlandse rechter scheidt in Nederland.** -/
theorem art10_55_alleenRechter (i : Scheidingsinstantie) : art10_55_magInNederland i = true ↔ i = .nederlandseRechter := by
  cases i <;> simp [art10_55_magInNederland]

/-- Een keuze voor het recht van de gemeenschappelijke vreemde nationaliteit (art. 10:56 lid 2). -/
inductive Scheidingskeuze where
  /-- a: gezamenlijk gekozen. -/
  | gezamenlijk
  /-- a: de keuze van een van beiden is onweersproken gebleven. -/
  | onweersproken
  /-- b: een van beiden koos, en de ander sprak tegen. -/
  | betwist
  deriving DecidableEq, Repr

/-- Art. 10:56 lid 1 tot en met 3: of het huwelijk kan worden ontbonden, bepaalt het Nederlandse recht, tenzij in het geding een rechtsgeldige
keuze is gedaan voor het recht van de gemeenschappelijke vreemde nationaliteit (`vreemd`). Lid 2 onder a: gezamenlijk of onweersproken; onder
b: door een van beiden terwijl beide een werkelijke maatschappelijke band met dat land hebben. Lid 3: de keuze is uitdrukkelijk of blijkt
voldoende duidelijk uit het verzoek- of verweerschrift (`Rechtskeuze`, als bij art. 10:10). -/
@[artikel "10:56" 1, artikel "10:56" 2, artikel "10:56" 3]
def art10_56_recht (vreemd : Option Staat) (keuze : Option (Scheidingskeuze × Rechtskeuze)) (beidenWerkelijkeBand : Bool) : Staat :=
  match vreemd, keuze with
  | some v, some (soort, k) =>
    if v != nederland && k.vormGoed && (soort != .betwist || beidenWerkelijkeBand) then v else nederland
  | _, _ => nederland

/-- **Een betwiste keuze telt alleen met een band van beiden; een onbetwiste niet.** Zonder gedeelde vreemde nationaliteit of zonder keuze, of
met een keuze die niet duidelijk blijkt, geldt Nederlands recht. -/
theorem art10_56_uitzondering :
    let k : Rechtskeuze := ⟨true, true, false⟩
    art10_56_recht (some "F") (some (.gezamenlijk, k)) false = "F" ∧ art10_56_recht (some "F") (some (.onweersproken, k)) false = "F" ∧
    art10_56_recht (some "F") (some (.betwist, k)) false = nederland ∧ art10_56_recht (some "F") (some (.betwist, k)) true = "F" ∧
    art10_56_recht none (some (.gezamenlijk, k)) true = nederland ∧ art10_56_recht (some "F") none true = nederland ∧
    art10_56_recht (some "F") (some (.gezamenlijk, ⟨true, false, false⟩)) true = nederland := by decide

/-- Art. 10:56 met Boek 1: onder Nederlands recht beslist art. 1:150 en volgende of het verzoek wordt toegewezen; onder vreemd recht dat recht
(invoer). -/
@[artikel "10:56" 1]
def art10_56_toewijzen (recht : Staat) (v : Scheidingsverzoek) (volgensVreemdRecht : Bool) : Bool :=
  if recht = nederland then v.toewijzen else volgensVreemdRecht

/-- **Onder Nederlands recht doet de uitkomst naar het vreemde recht er niet toe.** -/
theorem art10_56_toewijzen_nederlands (v : Scheidingsverzoek) (a b : Bool) :
    art10_56_toewijzen nederland v a = art10_56_toewijzen nederland v b := rfl

/-- Een in het buitenland verkregen ontbinding of scheiding van tafel en bed (art. 10:57). -/
structure BuitenlandseScheiding where
  behoorlijkeRechtspleging : Bool
  doorRechterOfAutoriteit : Bool
  rechtsmachtToekwam : Bool
  /-- De wederpartij stemde tijdens de procedure uitdrukkelijk of stilzwijgend in. -/
  ingestemd : Bool := false
  /-- De wederpartij berustte na afloop in de uitspraak. -/
  berust : Bool := false
  /-- Art. 10:59. -/
  strijdOpenbareOrde : Bool := false
  /-- Het is een scheiding van tafel en bed, geen ontbinding. -/
  tafelEnBed : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:57 lid 1: erkend na een behoorlijke rechtspleging, uitgesproken door een rechter of autoriteit met rechtsmacht. -/
@[artikel "10:57" 1]
def BuitenlandseScheiding.lid1 (s : BuitenlandseScheiding) : Bool :=
  s.behoorlijkeRechtspleging && s.doorRechterOfAutoriteit && s.rechtsmachtToekwam

/-- Art. 10:57 lid 1 en 2 en art. 10:59: erkend volgens lid 1, of omdat de wederpartij instemde of berustte, en een ontbinding nooit tegen de openbare orde.
Art. 10:59 noemt alleen "een in het buitenland tot stand gekomen ontbinding"; zie BEVINDINGEN.md. -/
@[artikel "10:57" 2, artikel "10:59"]
def BuitenlandseScheiding.erkend (s : BuitenlandseScheiding) : Bool :=
  (s.lid1 || s.ingestemd || s.berust) && !(!s.tafelEnBed && s.strijdOpenbareOrde)

/-- **Instemming of berusting heelt elk gebrek van lid 1.** Zonder dat is elke voorwaarde van lid 1 nodig. -/
theorem art10_57_lid2_heelt :
    let s (a b c i r : Bool) : BuitenlandseScheiding := ⟨a, b, c, i, r, false, false⟩
    (s false false false true false).erkend = true ∧ (s false false false false true).erkend = true ∧
    (s false true true false false).erkend = false ∧ (s true false true false false).erkend = false ∧
    (s true true false false false).erkend = false ∧ (s true true true false false).erkend = true := by decide

/-- **De openbare orde van art. 10:59 gaat voor alles, ook voor instemming, maar alleen bij een ontbinding.** -/
theorem art10_59_ordeGaatVoor (s : BuitenlandseScheiding) (h : s.strijdOpenbareOrde = true) (ho : s.tafelEnBed = false) : s.erkend = false := by
  simp [BuitenlandseScheiding.erkend, h, ho]

/-- **Bij een scheiding van tafel en bed geeft de tekst van art. 10:59 geen weigering.** -/
theorem art10_59_tafelEnBed : BuitenlandseScheiding.erkend ⟨true, true, true, false, false, true, true⟩ = true := by decide

/-- Een ontbinding door alleen een eenzijdige verklaring van een echtgenoot (art. 10:58). -/
structure Verstoting where
  /-- a: een ontbinding in deze vorm past bij een nationaal recht van de echtgenoot die ontbond. -/
  volgensNationaalRecht : Bool
  /-- b: zij heeft rechtsgevolg in de staat waar zij geschiedde. -/
  werktDaar : Bool
  /-- c: de ander stemde duidelijk in of berustte. -/
  anderStemdeInOfBerustte : Bool
  strijdOpenbareOrde : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:58 en 10:59: alle drie de voorwaarden, en geen strijd met de openbare orde. -/
@[artikel "10:58", artikel "10:59"]
def Verstoting.erkend (v : Verstoting) : Bool :=
  v.volgensNationaalRecht && v.werktDaar && v.anderStemdeInOfBerustte && !v.strijdOpenbareOrde

/-- **Zonder instemming of berusting van de ander geen erkenning,** hoe geldig de verstoting daar ook is. -/
theorem art10_58_instemmingNodig (v : Verstoting) (h : v.anderStemdeInOfBerustte = false) : v.erkend = false := by
  simp [Verstoting.erkend, h]

/-- De voorwaarden a en b zijn elk nodig. -/
theorem art10_58_alleNodig : Verstoting.erkend ⟨true, true, true, false⟩ = true ∧ Verstoting.erkend ⟨false, true, true, false⟩ = false ∧
    Verstoting.erkend ⟨true, false, true, false⟩ = false ∧ Verstoting.erkend ⟨true, true, true, true⟩ = false := by decide

end Wetgeving.BurgerlijkWetboek

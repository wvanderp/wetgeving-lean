import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Naam
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.BurgerlijkeStand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Algemeen
import Wetgeving.Rijk.RijkswetNederlanderschap.H04.Naturalisatie

/-!
# Burgerlijk Wetboek Boek 10, titel 2: de naam (art. 10:18 t/m 10:26)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Art. 10:18 heeft geen norm: het zegt dat de titel mede uitvoering geeft aan het Verdrag van München van 5 september 1980 (Trb. 1981, 72).
Art. 10:19 lid 1 en 2 geven het naamrecht van een vreemdeling; art. 10:20 dat van een Nederlander. Art. 10:19 volgt de terugverwijzing
van het IPR van de staat van de nationaliteit (art. 10:5 volgt die niet): dat staat in `art10_19_renvoi`. De naamregels van Boek 1
(art. 1:5, 1:24 en 1:233) worden gebruikt waar ze er zijn.

Waar de wet een oordeel vraagt (`andereGrond`, `inhoudBekend`, `onverenigbaar`, `nlDoorErkenning`), is dat invoer (ADR 0003). Het
recht van een andere staat dat niet in Lean staat, is invoer in de vorm van een terugverwijzing (`terug`) of een `Bool`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het naamrecht van een vreemdeling (art. 10:19) -/

/-- Art. 10:19 lid 1, tweede zin, en lid 2 (waar het naamrecht het recht van de staat is): het recht van een staat, met zijn regels van
internationaal privaatrecht. `terug` geeft per staat waarnaar het IPR voor de naam terugverwijst (`none`: niet). Dat wordt hier gevolgd, in
één stap; anders dan bij art. 10:5. -/
@[artikel "10:19" 1, artikel "10:19" 2]
def art10_19_renvoi (s : Staat) (terug : Staat → Option Staat) : Staat := (terug s).getD s

/-- Vraagsoort voor de omstandigheden van art. 10:19 lid 1. -/
inductive Vraagsoort where
  /-- De geslachtsnaam en de voornamen zelf. -/
  | naam
  /-- Elke andere vraag. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 10:19 lid 1, derde zin: de omstandigheden waarvan de naam afhangt, worden uitsluitend voor de naam beoordeeld naar het naamrecht
(`naamrecht`). Voor elke andere vraag blijft het recht van die vraag zelf gelden (`eigenRecht`). -/
@[artikel "10:19" 1]
def art10_19_lid1_omstandigheden (naamrecht eigenRecht : Staat) : Vraagsoort → Staat
  | .naam => naamrecht
  | .andere => eigenRecht

/-- **Het naamrecht en het eigen recht kunnen verschillen: de vraag naar de naam volgt het naamrecht, elke andere vraag het eigen recht.** -/
theorem art10_19_lid1_omstandigheden_naamAnders (naamrecht eigenRecht : Staat) (h : naamrecht ≠ eigenRecht) :
    art10_19_lid1_omstandigheden naamrecht eigenRecht .naam ≠ art10_19_lid1_omstandigheden naamrecht eigenRecht .andere := by
  exact h

/-- Art. 10:19 lid 1: de geslachtsnaam en de voornamen van een vreemdeling met één nationaliteit worden bepaald door het recht van die staat.
Een vreemdeling is hier iemand zonder de Nederlandse nationaliteit; een Nederlander valt onder art. 10:20. Met meer nationaliteiten geldt lid 2
(hier `none`). -/
@[artikel "10:19" 1]
def art10_19_lid1 (p : Nationaliteiten) (terug : Staat → Option Staat) : Option Staat :=
  match p.staten with
  | [s] => if s == nederland then none else some (art10_19_renvoi s terug)
  | _ => none

/-- Een vreemdeling met meer dan één nationaliteit, zonder de Nederlandse: de voorwaarde van art. 10:19 lid 2. -/
def Nationaliteiten.vreemdMeer (p : Nationaliteiten) : Bool :=
  decide (2 ≤ p.staten.length) && !(p.staten.contains nederland)

/-- **Twee nationaliteiten, geen daarvan Nederlands: dat is een vreemdeling met meer nationaliteiten, en valt onder lid 2.** -/
theorem art10_19_lid2_tweeNationaliteiten (a b : Staat) (ha : a ≠ nederland) (hb : b ≠ nederland) :
    Nationaliteiten.vreemdMeer { staten := [a, b] } = true := by
  simp [Nationaliteiten.vreemdMeer, ha, hb, Ne.symm ha, Ne.symm hb]

/-- **Eén nationaliteit is geen meer dan één: lid 2 geldt daar niet.** -/
theorem art10_19_lid2_eenNationaliteit (a : Staat) : Nationaliteiten.vreemdMeer { staten := [a] } = false := by
  simp [Nationaliteiten.vreemdMeer]

/-- Art. 10:19 lid 2: een vreemdeling met meer nationaliteiten heeft als nationale recht het recht van de nationaliteit die tevens zijn gewone
verblijfplaats is, of bij gebreke daaraan van de staat waarmee hij het nauwst is verbonden (art. 10:11 lid 1, `Nationaliteiten.nationaalRecht`).
Dat gaat niet op als een rechtskeuze geldt voor het recht van een andere van zijn nationaliteiten (`keuze`). Die keuze telt alleen in goede
vorm volgens art. 10:10 (`uitdrukkelijk`, `anderszinsDuidelijk`); de toelating staat in lid 2 zelf. -/
@[artikel "10:19" 2]
def art10_19_lid2 (p : Nationaliteiten) (terug : Staat → Option Staat) (keuze : Option Staat)
    (uitdrukkelijk anderszinsDuidelijk : Bool) : Option Staat :=
  if p.vreemdMeer then
    let gekozen : Option Staat := match keuze with
      | some k => if p.staten.contains k && Rechtskeuze.geldig ⟨true, uitdrukkelijk, anderszinsDuidelijk⟩ then some k else none
      | none => none
    match gekozen <|> p.nationaalRecht with
    | some s => some (art10_19_renvoi s terug)
    | none => none
  else none

/-- **Anders dan art. 10:5 volgt het naamrecht de terugverwijzing van het IPR: het naamrecht van de staat is dan het recht waarheen wordt
terugverwezen, niet de staat zelf.** -/
theorem art10_19_renvoiAnders (s t : Staat) (h : t ≠ s) :
    art10_19_renvoi s (fun _ => some t) ≠ art10_5_toepassing s (some t) := by
  simp [art10_19_renvoi, art10_5_toepassing]
  exact h

/-- **Een Nederlander met alleen de Nederlandse nationaliteit valt niet onder lid 1, maar onder art. 10:20.** -/
theorem art10_19_lid1_nederlander (t : Staat → Option Staat) :
    art10_19_lid1 { staten := [nederland] } t = none := by
  simp [art10_19_lid1, nederland]

/-- **Een Nederlander met meer nationaliteiten valt niet onder lid 2, maar onder art. 10:20.** -/
theorem art10_19_lid2_nederlander (p : Nationaliteiten) (t : Staat → Option Staat) (k : Option Staat) (u a : Bool)
    (h : nederland ∈ p.staten) : art10_19_lid2 p t k u a = none := by
  have hv : p.vreemdMeer = false := by simp [Nationaliteiten.vreemdMeer, h]
  unfold art10_19_lid2
  simp [hv]

/-- **Zonder rechtskeuze en zonder terugverwijzing geeft lid 2 het nationale recht van art. 10:11 lid 1.** -/
theorem art10_19_lid2_alsArt10_11 (p : Nationaliteiten) (u a : Bool) (h : p.vreemdMeer = true) :
    art10_19_lid2 p (fun _ => none) none u a = p.nationaalRecht := by
  rw [art10_19_lid2, if_pos h]
  cases hn : p.nationaalRecht <;> simp [art10_19_renvoi]

/-- **Een geldige rechtskeuze voor een van zijn nationaliteiten wint van het nationale recht, ook als de gewone verblijfplaats in een andere
staat ligt.** -/
theorem art10_19_lid2_keuzeWint (p : Nationaliteiten) (terug : Staat → Option Staat) (k : Staat) (u a : Bool)
    (h : p.vreemdMeer = true) (hk : k ∈ p.staten) (hv : (u || a) = true) :
    art10_19_lid2 p terug (some k) u a = some (art10_19_renvoi k terug) := by
  rw [art10_19_lid2, if_pos h]
  simp [hk, Rechtskeuze.geldig, Rechtskeuze.vormGoed, hv]

/-- **Een rechtskeuze die niet in goede vorm is (niet uitdrukkelijk en niet anderszins duidelijk), telt niet.** -/
theorem art10_19_lid2_vormEis (p : Nationaliteiten) (terug : Staat → Option Staat) (k : Staat)
    (h : p.vreemdMeer = true) (hk : k ∈ p.staten) :
    art10_19_lid2 p terug (some k) false false = art10_19_lid2 p terug none false false := by
  unfold art10_19_lid2
  rw [if_pos h, if_pos h]
  simp [hk, Rechtskeuze.geldig, Rechtskeuze.vormGoed]

/-- **Een rechtskeuze voor een staat die geen nationaliteit van de persoon is, telt niet.** -/
theorem art10_19_lid2_vreemdeKeuze (p : Nationaliteiten) (terug : Staat → Option Staat) (k : Staat)
    (h : p.vreemdMeer = true) (hk : k ∉ p.staten) (u a : Bool) :
    art10_19_lid2 p terug (some k) u a = art10_19_lid2 p terug none u a := by
  unfold art10_19_lid2
  rw [if_pos h, if_pos h]
  simp [hk]

/-- **Heeft een vreemdeling met meer nationaliteiten zijn gewone verblijfplaats in één van die staten, dan is dat het nationale recht.** Dat
is de regel van art. 10:11 lid 1, hier met de terugverwijzing van lid 2 erbij. -/
theorem art10_19_lid2_verblijfWint (p : Nationaliteiten) (v : Staat) (hv : p.verblijfplaats = some v) (hin : v ∈ p.staten)
    (h : p.vreemdMeer = true) (u a : Bool) :
    art10_19_lid2 p (fun _ => none) none u a = some v := by
  have hn : p.nationaalRecht = some v := art10_11_lid1_verblijfWint p v p.nauwstVerbonden hv hin
  rw [art10_19_lid2, if_pos h]
  simp [hn, art10_19_renvoi]

/-! ## De Nederlandse naam (art. 10:20) -/

/-- Art. 10:20: de geslachtsnaam en de voornamen van een Nederlander worden, ongeacht zijn andere nationaliteit, bepaald door het Nederlandse
recht. Dat geldt ook als vreemd recht geldt voor de familierechtelijke betrekkingen die de naam kunnen beïnvloeden (`_familierecht`). Het
geeft `some nederland` voor een Nederlander; anders zegt het artikel niets (`none`). -/
@[artikel "10:20"]
def art10_20_naamrecht (p : Nationaliteiten) (_familierecht : Staat) : Option Staat :=
  if p.staten.contains nederland then some nederland else none

/-- **Voor een Nederlander telt het familierecht niet: het Nederlandse recht blijft het naamrecht.** -/
theorem art10_20_familierechtTelt (p : Nationaliteiten) (f g : Staat) :
    art10_20_naamrecht p f = art10_20_naamrecht p g := rfl

/-- **Een Nederlander met een andere nationaliteit: art. 10:20 geeft het Nederlandse recht, en art. 10:19 zegt niets.** -/
theorem art10_20_naastArt10_19 (p : Nationaliteiten) (f : Staat) (t : Staat → Option Staat) (h : nederland ∈ p.staten) :
    art10_20_naamrecht p f = some nederland ∧ art10_19_lid1 p t = none ∧ art10_19_lid2 p t none true false = none := by
  refine ⟨by simp [art10_20_naamrecht, h], ?_, art10_19_lid2_nederlander p t none true false h⟩
  rcases p with ⟨staten, v, n⟩
  rcases staten with _ | ⟨s, _ | ⟨x, xs⟩⟩
  · simp at h
  · simp at h
    subst h
    simp [art10_19_lid1]
  · simp [art10_19_lid1]

/-! ## Een latere vermelding van een andere naam (art. 10:21) -/

/-- Art. 10:21: wie meer nationaliteiten heeft, kan de ambtenaar verzoeken op zijn geboorteakte later te laten vermelden de naam die hij voert in
overeenstemming met het niet toegepaste recht van een van die staten. `toegepast`: het naamrecht dat is toegepast (art. 10:19 of 10:20).
`staat`: de staat wiens recht het is. Dat kan alleen voor een van zijn nationaliteiten die niet de toegepaste is. -/
@[artikel "10:21"]
def art10_21_vermelding (p : Nationaliteiten) (toegepast : Option Staat) (verzoek : Bool) (staat : Staat) : Bool :=
  verzoek && decide (2 ≤ p.staten.length) && p.staten.contains staat && toegepast != some staat

/-- **Wie maar één nationaliteit heeft, kan geen latere vermelding van een andere naam vragen.** -/
theorem art10_21_eenNationaliteit (p : Nationaliteiten) (t : Option Staat) (v : Bool) (s : Staat) (h : p.staten.length < 2) :
    art10_21_vermelding p t v s = false := by
  simp [art10_21_vermelding, show ¬ (2 ≤ p.staten.length) from by omega]

/-- **De naam volgens het toegepaste recht kan niet ook als latere vermelding komen: die is al in de akte.** -/
theorem art10_21_nietToegepast (p : Nationaliteiten) (s : Staat) (v : Bool) :
    art10_21_vermelding p (some s) v s = false := by
  simp [art10_21_vermelding]

/-! ## Verandering van nationaliteit (art. 10:22) -/

/-- Art. 10:22 lid 1: bij verandering van nationaliteit is het recht van de staat van de nieuwe nationaliteit van toepassing, daaronder begrepen
de regels van dat recht over de gevolgen van de verandering voor de naam. De tekst noemt de terugverwijzing van het IPR niet. Lezing: het
woord "recht" heeft in art. 10:19 lid 1, tweede zin, de regels van het internationaal privaatrecht mee; zo volgt ook hier de terugverwijzing
(`art10_19_renvoi`). Die lezing staat in 10:19, niet in 10:22.
`nieuw`: de staat van de nieuwe nationaliteit. Zonder nieuwe nationaliteit (`none`) zegt lid 1 niets en blijft `voor` gelden. Lezing: verlies
zonder nieuwe nationaliteit valt niet onder lid 1; de tekst spreekt van "de nieuwe nationaliteit". -/
@[artikel "10:22" 1]
def art10_22_lid1 (nieuw : Option Staat) (terug : Staat → Option Staat) (voor : Staat) : Staat :=
  match nieuw with
  | some s => art10_19_renvoi s terug
  | none => voor

/-- **Na de verandering geldt art. 10:19 lid 1 voor de nieuwe nationaliteit.** -/
theorem art10_22_lid1_bindtAan10_19 (n : Staat) (t : Staat → Option Staat) (v : Staat) (h : n ≠ nederland) :
    art10_19_lid1 { staten := [n] } t = some (art10_22_lid1 (some n) t v) := by
  simp [art10_19_lid1, art10_22_lid1, h]

/-- **Zonder nieuwe nationaliteit verandert het naamrecht niet door lid 1.** -/
theorem art10_22_lid1_geenVerandering (t : Staat → Option Staat) (v : Staat) : art10_22_lid1 none t v = v := rfl

/-- Art. 10:22 lid 2: de verkrijging van het Nederlanderschap door een vreemdeling brengt geen wijziging in zijn geslachtsnaam en voornamen,
behalve in de gevallen van art. 10:25 onder b (`keuzeOptie`: bij de optie is onder dat onderdeel een naam gekozen, door de ouders of, als het kind
zestien was, door het kind zelf; elke naamskeuze onder b telt) en van de artikelen 6 lid 6 en
12 van de Rijkswet op het Nederlanderschap. Art. 12 lid 2 (`belang`, `toestemming`: de naamswijziging voor de inburgering) rekent deze regel
met de Rijkswet mee; art. 6 lid 6 staat als `vereist` hieronder (`rwn6lid6`: die bepaling geldt hier). -/
@[artikel "10:22" 2]
def art10_22_lid2_wijzigt (keuzeOptie belang toestemming rwn6lid6 : Bool) : Bool :=
  keuzeOptie || rwn6lid6 || Wetgeving.RijkswetNederlanderschap.art12_lid2_naamswijziging belang toestemming

/-- **Een verkrijging van het Nederlanderschap verandert de naam niet, tenzij een van de uitzonderingen geldt.** -/
theorem art10_22_lid2_zonderUitzondering : art10_22_lid2_wijzigt false false false false = false := rfl

/-- **Zonder keuze van 10:25 onder b, maar met art. 6 lid 6 van de Rijkswet, verandert de naam wel.** -/
theorem art10_22_lid2_rwn6Alleen : art10_22_lid2_wijzigt false false false true = true := rfl

/-- **Kiest de optie van 10:25 onder b een naam, dan verandert de naam.** -/
theorem art10_22_lid2_optie (belang toestemming rwn6lid6 : Bool) :
    art10_22_lid2_wijzigt true belang toestemming rwn6lid6 = true := by
  simp [art10_22_lid2_wijzigt]

/-! ## Afwijken van de akte zonder de inhoud van het recht (art. 10:23) -/

/-- Art. 10:23 lid 1: kan de ambtenaar de inhoud van het recht dat op de naam van toepassing is niet vaststellen, dan past hij het Nederlandse
recht toe. `vreemd`: het recht dat de naam zou bepalen; `inhoudBekend`: invoer, of de ambtenaar die inhoud kan vaststellen. -/
@[artikel "10:23" 1]
def art10_23_lid1_toegepast (vreemd : Staat) (inhoudBekend : Bool) : Staat :=
  if inhoudBekend then vreemd else nederland

/-- Art. 10:23 lid 1, tweede deel: als de ambtenaar het Nederlandse recht toepast omdat hij de inhoud van het andere recht niet kan vaststellen,
deelt hij dat onverwijld mee aan de officier van justitie. Dat geldt alleen als het andere recht een ander recht dan het Nederlandse is. -/
@[artikel "10:23" 1]
def art10_23_lid1_mededeling (vreemd : Staat) (inhoudBekend : Bool) : Bool :=
  !inhoudBekend && vreemd != nederland

/-- **Is de inhoud bekend, dan past de ambtenaar het andere recht toe en deelt hij niets mee.** -/
theorem art10_23_lid1_bekendGeenMededeling (vreemd : Staat) : art10_23_lid1_mededeling vreemd true = false := by
  simp [art10_23_lid1_mededeling]

/-- **Is het recht Nederlands, dan is er niets mee te delen: de inhoud is dan geen probleem.** -/
theorem art10_23_lid1_nederlandsGeenMededeling (i : Bool) : art10_23_lid1_mededeling nederland i = false := by
  simp [art10_23_lid1_mededeling, nederland]

/-- **Is de inhoud niet bekend en is het andere recht een ander recht dan het Nederlandse, dan past de ambtenaar het Nederlandse recht toe en
deelt hij dat mee.** -/
theorem art10_23_lid1_nietBekend (vreemd : Staat) (h : vreemd ≠ nederland) :
    art10_23_lid1_toegepast vreemd false = nederland ∧ art10_23_lid1_mededeling vreemd false = true := by
  simp [art10_23_lid1_toegepast, art10_23_lid1_mededeling, h]

/-- Art. 10:23 lid 2: een akte die zo is opgemaakt (lid 1, eerste deel: het Nederlandse recht toegepast omdat de inhoud van het andere recht niet
kon worden vastgesteld), kan met overeenkomstige toepassing van art. 1:24 Boek 1 worden verbeterd, op verzoek van een belanghebbende of op
vordering van het openbaar ministerie. `inhoudBekend` is dezelfde invoer als in lid 1. De akte is dus opgemaakt zonder de inhoud precies als
die niet bekend is; dan past lid 1 het Nederlandse recht toe (`art10_23_lid1_toegepast`). Het verzoek van een belanghebbende wordt van
rechtswege kosteloos behandeld; dat volgt uit de Wet op de rechtsbijstand, zie het `vereist` hieronder. -/
@[artikel "10:23" 2]
def art10_23_lid2_verbeterbaar (inhoudBekend belanghebbende openbaarMinisterie : Bool) : Bool :=
  !inhoudBekend && (belanghebbende || openbaarMinisterie)

/-- **Een akte waarin de inhoud van het andere recht bekend was, is op deze grond niet verbeterbaar, ook niet op verzoek of vordering.** -/
theorem art10_23_lid2_bekendNietVerbeterbaar (belanghebbende openbaarMinisterie : Bool) :
    art10_23_lid2_verbeterbaar true belanghebbende openbaarMinisterie = false := by
  simp [art10_23_lid2_verbeterbaar]

/-- **Een akte die is opgemaakt met het Nederlandse recht bij gebrek aan de inhoud van het andere, kan alleen op verzoek of vordering worden
verbeterd.** -/
theorem art10_23_lid2_zonderVerzoek (inhoudBekend : Bool) :
    art10_23_lid2_verbeterbaar inhoudBekend false false = false := by
  simp [art10_23_lid2_verbeterbaar]

/-- **Een OM kan de verbetering vorderen, ook zonder verzoek van een belanghebbende.** -/
theorem art10_23_lid2_omAlleen : art10_23_lid2_verbeterbaar false false true = true := rfl

/-- **De verbetering van zo'n akte gaat langs de rechtbank: art. 1:24 lid 1 Boek 1 kent geen andere weg voor een misslag.** -/
theorem art10_23_lid2_rechtbank : Registerfout.onvolledigOfMisslag.rechtbankNodig = true := rfl

/-! ## Erkenning van een naam uit het buitenland (art. 10:24) -/

/-- Art. 10:24 lid 1: een geslachtsnaam of voornamen die buiten Nederland zijn vastgelegd (bij de geboorte, of door een wijziging in de
persoonlijke staat) in een akte van een bevoegde instantie, opgemaakt volgens de plaatselijke voorschriften, worden in Nederland erkend.
`akteBevoegd`: invoer, die voorwaarden zijn vervuld. `onverenigbaar`: invoer, het oordeel dat erkenning onverenigbaar is met de openbare orde.
`andereGrond`: invoer, dat oordeel rust op meer dan alleen het feit dat een ander recht is toegepast. Erkenning mag niet worden geweigerd op de
enkele grond dat een ander recht is toegepast; dat is de enige uitsluiting in lid 1. -/
@[artikel "10:24" 1]
def art10_24_lid1_erkend (akteBevoegd onverenigbaar andereGrond : Bool) : Bool :=
  akteBevoegd && !(onverenigbaar && andereGrond)

/-- **Een ander recht dat is toegepast, is op zichzelf geen reden om de naam niet te erkennen.** -/
theorem art10_24_lid1_enkeleGrond : art10_24_lid1_erkend true true false = true := rfl

/-- **Is er naast het andere recht nog een onverenigbaarheid met de openbare orde, dan wordt de naam niet erkend.** -/
theorem art10_24_lid1_weigert : art10_24_lid1_erkend true true true = false := rfl

/-- Art. 10:24 lid 2: lid 1 laat art. 10:25 onverlet. De erkende naam (`erkend`) kan dus nog worden veranderd door een naamskeuze volgens art. 10:25
(`keuze`). -/
@[artikel "10:24" 2]
def art10_24_lid2_naam (erkend : Geslachtsnaam) (keuze : Option Geslachtsnaam) : Geslachtsnaam :=
  keuze.getD erkend

/-- **Erkenning sluit de naamskeuze van art. 10:25 niet uit: de gekozen naam gaat voor de erkende naam.** -/
theorem art10_24_lid2_keuzeGaatVoor (e k : Geslachtsnaam) : art10_24_lid2_naam e (some k) = k := rfl

/-! ## Naamskeuze na een buitenlandse gebeurtenis (art. 10:25) -/

/-- De onderdelen a tot en met f van art. 10:25 lid 1. -/
inductive Onderdeel25 where
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

/-- De namen die 1:5 voor het geval van een onderdeel toestaat. Onder a en f geldt 1:5 lid 2 (erkenning of vaststelling van het ouderschap); onder
b, d en e de geboorte met twee ouders (1:5 lid 4 en 5 onder a; onder b noemt art. 10:25 geen lid van 1:5, dit is de lezing); onder c de adoptie
door twee adoptanten: de namen van lid 3 zin 2 (`adoptieOverig`). Zin 1 en zin 4 geven dezelfde namen (`art10_25_lid1_c_zinnen`). Zin 3, één
adoptant, past niet bij "hun beider" in c; dat is een lezing. -/
def Onderdeel25.naamgeval : Onderdeel25 → Naamgeval
  | .a | .f => .erkenningOfVaststelling
  | .b | .d | .e => .geboorteTweeOuders
  | .c => .adoptieOverig

/-- Wie de naamskeuze mag afleggen (art. 10:25 lid 1). -/
inductive Keuzemaker where
  /-- De moeder en de erkenner (onder a). -/
  | moederEnErkenner
  /-- De moeder en de persoon wiens ouderschap gerechtelijk is vastgesteld (onder f). -/
  | moederEnVastgesteldeOuder
  /-- De ouders gezamenlijk (onder b, c, d en e). -/
  | ouders
  /-- Het kind zelf, als het zestien jaar is of was (onder a, b, c en f). -/
  | kind
  deriving DecidableEq, Repr

/-- Binnen twee jaar na het moment `gebeurtenis`: de termijn van art. 10:25 lid 1 onder a, c, e en f. -/
def binnenTweeJaar (verklaring gebeurtenis : Datum) : Bool :=
  decide (verklaring.nr ≤ Kalender.jarenLater gebeurtenis.nr 2)

/-- Het kind heeft op het moment `op` zestien jaar bereikt. -/
def zestienOp (geboren op : Datum) : Bool := geboren.leeftijdBereikt op 16

/-- **De termijn van twee jaar loopt tot en met de dag twee jaar later, en niet langer.** -/
theorem binnenTweeJaar_grens :
    binnenTweeJaar ⟨2028, 6, 1⟩ ⟨2026, 6, 1⟩ = true ∧ binnenTweeJaar ⟨2028, 6, 2⟩ ⟨2026, 6, 1⟩ = false := by
  decide +kernel

/-- **Zestien is het kind op de zestiende verjaardag zelf, niet een dag eerder.** -/
theorem zestienOp_grens :
    zestienOp ⟨2010, 6, 1⟩ ⟨2026, 6, 1⟩ = true ∧ zestienOp ⟨2010, 6, 2⟩ ⟨2026, 6, 1⟩ = false := by
  decide +kernel

/-- Art. 10:25 lid 1 onder a: een kind dat buiten Nederland rechtsgeldig is erkend of gewettigd, en daardoor het Nederlanderschap heeft verkregen of
behouden, heeft geen naam volgens 1:5 lid 2 gekregen (`naamOnbepaald`). De moeder en de erkenner mogen dan alsnog, tot twee jaar na de erkenning
of wettiging, gezamenlijk verklaren. Was het kind op dat moment zestien, dan mag het zelf binnen dezelfde termijn verklaren.
`nlDoorErkenning`: invoer, het Nederlanderschap is door die erkenning verkregen of behouden. -/
@[artikel "10:25" 1]
def art10_25_lid1_a (geboren erkenning verklaring : Datum) (buitenlands nlDoorErkenning naamOnbepaald : Bool) : List Keuzemaker :=
  if buitenlands && nlDoorErkenning && naamOnbepaald && binnenTweeJaar verklaring erkenning then
    .moederEnErkenner :: (if zestienOp geboren erkenning then [.kind] else [])
  else []

/-- Art. 10:25 lid 1 onder b: een kind dat tijdens zijn minderjarigheid door een Nederlander is erkend, of door wettiging het kind van een Nederlander
is geworden, verkrijgt door optie het Nederlanderschap. Staat het op het moment van de optie tot beide ouders in familierechtelijke betrekking
(`beideOuders`), dan verklaren de ouders ter gelegenheid van de optie gezamenlijk. Was het kind op dat moment zestien, dan "verklaart het zelf", in plaats van de ouders.
Hier geldt geen termijn van twee jaar. `erkenning` is het moment van erkenning of wettiging; `optie` het moment van de optie.
`meerderjarigVerklaard`: invoer, of het kind al vóór de erkenning met toepassing van art. 1:253ha meerderjarig was verklaard. Dan was het bij de
erkenning niet minderjarig (1:233) en valt het niet onder b. Een verklaring na de erkenning telt niet mee; de aanroeper geeft dan `false`. Er is
geen standaardwaarde: de aanroeper moet dat zeggen. -/
@[artikel "10:25" 1]
def art10_25_lid1_b (geboren erkenning optie : Datum) (erkendDoorNederlander beideOuders meerderjarigVerklaard : Bool) : List Keuzemaker :=
  if erkendDoorNederlander && art1_233_minderjarig geboren erkenning meerderjarigVerklaard && beideOuders then
    if zestienOp geboren optie then [.kind] else [.ouders]
  else []

/-- Art. 10:25 lid 1 onder c: een kind dat door een buiten Nederland uitgesproken adoptie het Nederlanderschap heeft verkregen, en wiens naam na de
adoptie niet is bepaald volgens 1:5 lid 3 (`naamOnbepaald`), kunnen de ouders alsnog gezamenlijk verklaren, tot twee jaar nadat de uitspraak in
kracht van gewijsde is gegaan (`gewijsde`). Was het kind op dat moment zestien, dan kan het zelf binnen dezelfde termijn verklaren. -/
@[artikel "10:25" 1]
def art10_25_lid1_c (geboren gewijsde verklaring : Datum) (buitenlandseAdoptie nlDoorAdoptie naamOnbepaald : Bool) : List Keuzemaker :=
  if buitenlandseAdoptie && nlDoorAdoptie && naamOnbepaald && binnenTweeJaar verklaring gewijsde then
    .ouders :: (if zestienOp geboren gewijsde then [.kind] else [])
  else []

/-- Art. 10:25 lid 1 onder d: de verklaring van 1:5 lid 4 kan voor de geboorte worden afgelegd, als ten minste een van de ouders op dat moment het
Nederlanderschap bezit. `ouderNederlander` geeft per ouder, als invoer (een feit), of die op dat moment het Nederlanderschap bezit. Dat ten minste
een van hen het bezit, is de norm van deze regel en staat daarom hier, niet bij de aanroeper. De verklaring is van de ouders. -/
@[artikel "10:25" 1]
def art10_25_lid1_d (ouderNederlander : List Bool) : List Keuzemaker :=
  if ouderNederlander.any id then [.ouders] else []

/-- Art. 10:25 lid 1 onder e: een buiten Nederland geboren kind dat door geboorte in familierechtelijke betrekking tot beide ouders staat en het
Nederlanderschap bezit, en waarvan de naam in de geboorteakte niet is bepaald volgens 1:5 lid 4 (`naamOnbepaald`), kunnen de ouders gezamenlijk
alsnog verklaren, tot twee jaar na de geboorte. Het kind zelf kan hier niet verklaren. -/
@[artikel "10:25" 1]
def art10_25_lid1_e (geboren verklaring : Datum) (buitenlandsGeboren beideOuders nlBezit naamOnbepaald : Bool) : List Keuzemaker :=
  if buitenlandsGeboren && beideOuders && nlBezit && naamOnbepaald && binnenTweeJaar verklaring geboren then [.ouders] else []

/-- Art. 10:25 lid 1 onder f: het ouderschap van een kind is buiten Nederland rechtsgeldig vastgesteld, en het kind heeft daardoor het
Nederlanderschap verkregen of behouden. Is de naam na de vaststelling niet bepaald volgens 1:5 lid 2 (`naamOnbepaald`), dan kunnen de moeder en
de persoon wiens ouderschap gerechtelijk is vastgesteld gezamenlijk verklaren, tot twee jaar nadat de beslissing in kracht van gewijsde is
gegaan (`gewijsde`). Was het kind op dat moment zestien, dan kan het zelf binnen die termijn verklaren. -/
@[artikel "10:25" 1]
def art10_25_lid1_f (geboren gewijsde verklaring : Datum) (buitenlandsVastgesteld nlDoorOuderschap naamOnbepaald : Bool) : List Keuzemaker :=
  if buitenlandsVastgesteld && nlDoorOuderschap && naamOnbepaald && binnenTweeJaar verklaring gewijsde then
    .moederEnVastgesteldeOuder :: (if zestienOp geboren gewijsde then [.kind] else [])
  else []

/-- **Onder a verklaart alleen wie aan alle voorwaarden voldoet: buiten Nederland erkend, Nederlanderschap door die erkenning, naam niet bepaald,
binnen twee jaar.** -/
theorem art10_25_lid1_a_voorwaarden (g e v : Datum) (bu nl no : Bool) :
    art10_25_lid1_a g e v bu nl no ≠ [] ↔ (bu = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v e = true) := by
  cases bu <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v e <;> simp [art10_25_lid1_a, hb]

/-- **Onder a kan het kind zelf verklaren alleen als het op de erkenning zestien was, en binnen dezelfde voorwaarden.** -/
theorem art10_25_lid1_a_kind (g e v : Datum) (bu nl no : Bool) :
    Keuzemaker.kind ∈ art10_25_lid1_a g e v bu nl no ↔
      (bu = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v e = true ∧ zestienOp g e = true) := by
  cases bu <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v e <;> cases hz : zestienOp g e <;>
    simp [art10_25_lid1_a, hb, hz]

/-- **Onder b verklaren de ouders alleen als het kind als minderjarige is erkend door een Nederlander, en beide ouders het bij de optie hebben.** -/
theorem art10_25_lid1_b_voorwaarden (g e o : Datum) (ed bo mv : Bool) :
    art10_25_lid1_b g e o ed bo mv ≠ [] ↔ (ed = true ∧ art1_233_minderjarig g e mv = true ∧ bo = true) := by
  cases ed <;> cases bo <;> cases hm : art1_233_minderjarig g e mv <;> cases hz : zestienOp g o <;>
    simp [art10_25_lid1_b, hm, hz]

/-- **Was het kind al vóór de erkenning meerderjarig verklaard, dan valt het niet onder b, hoe de optie ook verloopt.** -/
theorem art10_25_lid1_b_meerderjarigVerklaard (g e o : Datum) (ed bo : Bool) :
    art10_25_lid1_b g e o ed bo true = [] := by
  simp [art10_25_lid1_b, art1_233_minderjarig]

/-- **Onder b kan het kind zelf verklaren alleen als het bij de optie zestien was.** -/
theorem art10_25_lid1_b_kind (g e o : Datum) (ed bo mv : Bool) :
    Keuzemaker.kind ∈ art10_25_lid1_b g e o ed bo mv ↔
      (ed = true ∧ art1_233_minderjarig g e mv = true ∧ bo = true ∧ zestienOp g o = true) := by
  cases ed <;> cases bo <;> cases hm : art1_233_minderjarig g e mv <;> cases hz : zestienOp g o <;>
    simp [art10_25_lid1_b, hm, hz]

/-- **Onder b verklaren de ouders alleen als het kind bij de optie nog geen zestien was; daarna is de keuze van het kind zelf.** -/
@[artikel "10:25" 1]
theorem art10_25_lid1_b_ouders (g e o : Datum) (ed bo mv : Bool) :
    Keuzemaker.ouders ∈ art10_25_lid1_b g e o ed bo mv ↔
      (ed = true ∧ art1_233_minderjarig g e mv = true ∧ bo = true ∧ zestienOp g o = false) := by
  cases ed <;> cases bo <;> cases hm : art1_233_minderjarig g e mv <;> cases hz : zestienOp g o <;>
    simp [art10_25_lid1_b, hm, hz]

/-- **Kiest het kind zelf onder b, vanaf zestien, dan verandert de naam ook: de keuze van het kind telt mee als keuze onder b (10:22 lid 2).** -/
theorem art10_22_lid2_kindKiestOptie (g e o : Datum) (ed bo mv : Bool) (h : Keuzemaker.kind ∈ art10_25_lid1_b g e o ed bo mv)
    (belang toestemming rwn6lid6 : Bool) :
    art10_22_lid2_wijzigt (decide (art10_25_lid1_b g e o ed bo mv ≠ [])) belang toestemming rwn6lid6 = true := by
  have hne : art10_25_lid1_b g e o ed bo mv ≠ [] := List.ne_nil_of_mem h
  simp [art10_22_lid2_wijzigt, hne]

/-- **Onder c verklaart alleen wie aan alle voorwaarden voldoet: buitenlandse adoptie, Nederlanderschap door die adoptie, naam niet bepaald, binnen twee jaar.** -/
theorem art10_25_lid1_c_voorwaarden (g w v : Datum) (bu nl no : Bool) :
    art10_25_lid1_c g w v bu nl no ≠ [] ↔ (bu = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v w = true) := by
  cases bu <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v w <;> simp [art10_25_lid1_c, hb]

/-- **Onder c kan het kind zelf verklaren alleen als het op de uitspraak zestien was, en binnen dezelfde voorwaarden.** -/
theorem art10_25_lid1_c_kind (g w v : Datum) (bu nl no : Bool) :
    Keuzemaker.kind ∈ art10_25_lid1_c g w v bu nl no ↔
      (bu = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v w = true ∧ zestienOp g w = true) := by
  cases bu <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v w <;> cases hz : zestienOp g w <;>
    simp [art10_25_lid1_c, hb, hz]

/-- **Onder e verklaren de ouders alleen als alle voorwaarden gelden: buitenlandse geboorte, beide ouders, Nederlanderschap, naam niet bepaald, binnen twee jaar.** -/
theorem art10_25_lid1_e_voorwaarden (g v : Datum) (bu bo nl no : Bool) :
    art10_25_lid1_e g v bu bo nl no ≠ [] ↔
      (bu = true ∧ bo = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v g = true) := by
  cases bu <;> cases bo <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v g <;> simp [art10_25_lid1_e, hb]

/-- **Onder f verklaren de moeder en de vastgestelde ouder alleen als alle voorwaarden gelden, binnen twee jaar na de uitspraak.** -/
theorem art10_25_lid1_f_voorwaarden (g w v : Datum) (bu nl no : Bool) :
    art10_25_lid1_f g w v bu nl no ≠ [] ↔ (bu = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v w = true) := by
  cases bu <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v w <;> simp [art10_25_lid1_f, hb]

/-- **Onder f kan het kind zelf verklaren alleen als het op de uitspraak zestien was, en binnen dezelfde voorwaarden.** -/
theorem art10_25_lid1_f_kind (g w v : Datum) (bu nl no : Bool) :
    Keuzemaker.kind ∈ art10_25_lid1_f g w v bu nl no ↔
      (bu = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v w = true ∧ zestienOp g w = true) := by
  cases bu <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v w <;> cases hz : zestienOp g w <;>
    simp [art10_25_lid1_f, hb, hz]

/-- **Onder a kan het kind zelf alleen verklaren als het op het moment van de erkenning zestien was.** -/
theorem art10_25_lid1_a_kindZestien (g e v : Datum) (bu nl no : Bool)
    (h : Keuzemaker.kind ∈ art10_25_lid1_a g e v bu nl no) : zestienOp g e = true := by
  unfold art10_25_lid1_a at h
  split at h
  · split at h
    · simp_all
    · simp_all
  · simp at h

/-- **Onder a verklaart niemand na de termijn van twee jaar.** -/
theorem art10_25_lid1_a_termijn (g e v : Datum) (bu nl no : Bool) (h : binnenTweeJaar v e = false) :
    art10_25_lid1_a g e v bu nl no = [] := by
  simp [art10_25_lid1_a, h]

/-- **Onder e kan het kind zelf niet verklaren; alleen de ouders gezamenlijk.** -/
theorem art10_25_lid1_e_geenKind (g v : Datum) (bu bo nl no : Bool) :
    Keuzemaker.kind ∉ art10_25_lid1_e g v bu bo nl no := by
  unfold art10_25_lid1_e
  split <;> simp

/-- **Voor de geboorte kunnen de ouders alleen verklaren als een van hen Nederlander is.** -/
theorem art10_25_lid1_d_voorGeboorte :
    art10_25_lid1_d [false, false] = [] ∧ art10_25_lid1_d [false] = [] ∧ art10_25_lid1_d [true] = [.ouders] :=
  ⟨rfl, rfl, rfl⟩

/-- **Het is genoeg dat één van de ouders het Nederlanderschap bezit, ook als de ander het niet heeft.** -/
theorem art10_25_lid1_d_eenVolstaat :
    art10_25_lid1_d [false, true] = [.ouders] ∧ art10_25_lid1_d [true, false] = [.ouders] :=
  ⟨rfl, rfl⟩

/-- Art. 10:25 lid 2: bij onder b wordt de verklaring afgelegd ten overstaan van de ambtenaar van de burgerlijke stand van de gemeente waar de
optie in ontvangst wordt genomen (`bijOptiegemeente`). In de overige gevallen kan de verklaring ten overstaan van iedere ambtenaar. -/
@[artikel "10:25" 2]
def art10_25_lid2_ambtenaar (onderdeel : Onderdeel25) (bijOptiegemeente : Bool) : Bool :=
  onderdeel != Onderdeel25.b || bijOptiegemeente

/-- **Onder b moet de verklaring bij de ambtenaar van de optiegemeente; onder de andere onderdelen niet.** -/
theorem art10_25_lid2_onderB : art10_25_lid2_ambtenaar .b false = false ∧ art10_25_lid2_ambtenaar .a false = true := ⟨rfl, rfl⟩

/-- Art. 10:25 lid 3: heeft het kind naast de Nederlandse nog een of meer andere nationaliteiten, dan kan ook de geslachtsnaam worden gekozen die
het kind alleen volgens het recht van een van die andere nationaliteiten zou kunnen krijgen. `volgensVreemdRecht`: invoer, of die naam alleen
uit dat recht volgt. De verkrijging van een nationaliteit na registratie is een feit dat de aanroeper in `p` opneemt. -/
@[artikel "10:25" 3]
def art10_25_lid3_vreemdeNaam (p : Nationaliteiten) (volgensVreemdRecht : Geslachtsnaam → Bool) (k : Geslachtsnaam) : Bool :=
  p.staten.contains nederland && decide (2 ≤ p.staten.length) && volgensVreemdRecht k

/-- De naam die bij een keuze van onderdeel `o` mag: wat 1:5 voor dat geval toestaat, of een naam van lid 3. De nationaliteiten van het kind en
het andere recht zijn invoer. Onder lid 1 onder g telt de andere nationaliteit niet mee: dat zit in deze functie. -/
@[artikel "10:25" 1, artikel "10:25" 3]
def art10_25_naamMag (o : Onderdeel25) (n : Naambronnen) (p : Nationaliteiten) (volgensVreemdRecht : Geslachtsnaam → Bool)
    (k : Geslachtsnaam) : Bool :=
  o.naamgeval.keuzeToegestaan n k || art10_25_lid3_vreemdeNaam p volgensVreemdRecht k

/-- **Onder lid 1 onder g telt de andere nationaliteit niet mee: een naam die 1:5 voor het onderdeel toestaat, mag ook als het kind geen andere
nationaliteit heeft, en met elke nationaliteit.** -/
theorem art10_25_lid1_g_lid1Naam (o : Onderdeel25) (n : Naambronnen) (p : Nationaliteiten) (f : Geslachtsnaam → Bool) (k : Geslachtsnaam)
    (h : o.naamgeval.keuzeToegestaan n k = true) : art10_25_naamMag o n p f k = true := by
  simp [art10_25_naamMag, h]

/-- **Voor een naam die niet uit lid 3 volgt, maakt een andere nationaliteit van het kind geen verschil: lid 1 onder g.** -/
theorem art10_25_lid1_g_onverschillig (o : Onderdeel25) (n : Naambronnen) (p q : Nationaliteiten) (f : Geslachtsnaam → Bool)
    (k : Geslachtsnaam) (hf : f k = false) : art10_25_naamMag o n p f k = art10_25_naamMag o n q f k := by
  simp [art10_25_naamMag, art10_25_lid3_vreemdeNaam, hf]

/-- **De oorspronkelijke naam van het kind kan onder c, bij een adoptie door twee personen, maar onder a niet.** Het voorbeeld: de moeder heet De Vries,
de erkenner Smit, het kind Jansen; het kind heeft geen Nederlandse nationaliteit en dus geen lid 3. -/
theorem art10_25_cWelANiet :
    art10_25_naamMag .c ⟨["De Vries"], ["Smit"], ["Jansen"]⟩ { staten := ["Frankrijk"] } (fun _ => false) ["Jansen"] = true ∧
      art10_25_naamMag .a ⟨["De Vries"], ["Smit"], ["Jansen"]⟩ { staten := ["Frankrijk"] } (fun _ => false) ["Jansen"] = false := by
  constructor
  · decide
  · decide

/-- **De namen die c toestaat, zijn die van lid 3 zin 2, en ook die van zin 1 en zin 4: voor twee adoptanten maakt de zin niet uit.** -/
theorem art10_25_lid1_c_zinnen (n : Naambronnen) (k : Geslachtsnaam) :
    Naamgeval.adoptieGehuwdManVrouw.keuzeToegestaan n k = (Onderdeel25.naamgeval .c).keuzeToegestaan n k ∧
      Naamgeval.partneradoptie.keuzeToegestaan n k = (Onderdeel25.naamgeval .c).keuzeToegestaan n k := by
  constructor <;> rfl

/-- **Een naam die 1:5 voor onderdeel a niet toestaat, en die ook geen naam van lid 3 is, kan onder a niet.** -/
theorem art10_25_naamUit15 (n : Naambronnen) (p : Nationaliteiten) (f : Geslachtsnaam → Bool) (k : Geslachtsnaam)
    (h1 : Naamgeval.erkenningOfVaststelling.keuzeToegestaan n k = false)
    (h2 : art10_25_lid3_vreemdeNaam p f k = false) : art10_25_naamMag .a n p f k = false := by
  simp [art10_25_naamMag, Onderdeel25.naamgeval, h1, h2]

/-- **Lid 3 geeft alleen een extra naam als het kind meer nationaliteiten heeft, waarvan één Nederlands.** -/
theorem art10_25_lid3_alleenMeer (p : Nationaliteiten) (f : Geslachtsnaam → Bool) (k : Geslachtsnaam) (h : p.staten.length < 2) :
    art10_25_lid3_vreemdeNaam p f k = false := by
  simp [art10_25_lid3_vreemdeNaam, show ¬ (2 ≤ p.staten.length) from by omega]

/-! ## Akten van voor 1990 (art. 10:26) -/

/-- Art. 10:26: de vermelding van de geslachtsnaam en de voornamen in een akte die vóór 1 januari 1990 in de registers is opgenomen, wordt op
verzoek van een belanghebbende gewijzigd volgens deze titel, door een latere vermelding. Gaat het om een vreemdeling (`vreemdeling`), dan moet de
wijziging blijken uit een stuk van een bevoegde autoriteit van het land van zijn nationaliteit (`stuk`). -/
@[artikel "10:26"]
def art10_26_wijzigt (opgenomen : Datum) (verzoek vreemdeling stuk : Bool) : Bool :=
  verzoek && decide (opgenomen.nr < (⟨1990, 1, 1⟩ : Datum).nr) && (!vreemdeling || stuk)

/-- De vermelding na de wijziging: de naam volgens deze titel (`naamVolgensTitel`), of de oude vermelding als er niet wordt gewijzigd. -/
@[artikel "10:26"]
def art10_26_naam (wijzigt : Bool) (naamVolgensTitel vermeld : Geslachtsnaam) : Geslachtsnaam :=
  if wijzigt then naamVolgensTitel else vermeld

/-- **Wordt een akte van voor 1990 gewijzigd, dan staat in de vermelding de naam volgens deze titel.** -/
theorem art10_26_naam_voor1990 (n o : Geslachtsnaam) :
    art10_26_naam (art10_26_wijzigt ⟨1980, 1, 1⟩ true false false) n o = n := by
  have h : art10_26_wijzigt ⟨1980, 1, 1⟩ true false false = true := by decide +kernel
  simp [art10_26_naam, h]

/-- **Voor een akte van voor 1990 telt een Nederlander zonder stuk mee, en een vreemdeling met het stuk van zijn autoriteit.** -/
theorem art10_26_stukOfNl :
    art10_26_wijzigt ⟨1980, 1, 1⟩ true true true = true ∧ art10_26_wijzigt ⟨1980, 1, 1⟩ true false false = true := by
  decide +kernel

/-- **Een akte van na 1990 wordt niet met een latere vermelding gewijzigd.** -/
theorem art10_26_na1990 (d : Datum) (h : (⟨1990, 1, 1⟩ : Datum).nr ≤ d.nr) (v vr st : Bool) :
    art10_26_wijzigt d v vr st = false := by
  simp [art10_26_wijzigt, Nat.not_lt.mpr h]

/-- **Bij een vreemdeling zonder stuk van de autoriteit van zijn nationaliteit wordt een akte van voor 1990 niet gewijzigd.** -/
theorem art10_26_vreemdZonderStuk (d : Datum) (h : d.nr < (⟨1990, 1, 1⟩ : Datum).nr) :
    art10_26_wijzigt d true true false = false := by
  simp [art10_26_wijzigt, h]

/-! ## Vereist: wat in een andere regeling ligt en hier nog niet in Lean staat -/

vereist RijkswetNederlanderschap art "6" lid 6 voor art10_22_lid2_wijzigt omdat "art. 10:22 lid 2 laat de naam ook wijzigen volgens art. 6 lid 6 van de Rijkswet op het Nederlanderschap; die bepaling staat nog niet in Lean"

vereist WetOpDeRechtsbijstand voor art10_23_lid2_verbeterbaar omdat "art. 10:23 lid 2: het verzoek van een belanghebbende wordt van rechtswege kosteloos behandeld; de Wet op de rechtsbijstand staat in Lean zonder regels en het artikel is niet vastgesteld (geen netwerk, de XML van die wet is niet in de cache)"

end Wetgeving.BurgerlijkWetboek

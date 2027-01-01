import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidOpgave

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 6: een wijziging in de gegevens, schade, bedingen en benadeling (art. 7:655 lid 3, 4, 9 en 11)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De gegevens, de vorm en de termijnen staan in `ArbeidOpgave.lean`. De genummerde lezingen staan in de kop van dat bestand, met de andere lezing erbij. Hier staan ook de verbanden met de loonstrook (art. 7:626) en met onvoorspelbare werktijden (art. 7:628b). Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wijzigingen (art. 7:655 lid 3, laatste zin) -/

/-- Art. 7:655 lid 3: hoeft deze wijziging niet te worden opgegeven? Een wettelijk voorschrift nooit; een cao of andere regeling alleen als het laatste stuk dat het gegeven voor de wijziging noemt, goed of fout, er goed naar verwijst "op grond van lid 2" (lezing 8 en 15). Zijn er twee laatste stukken, met dezelfde `op` en `vanaf`, dan is een goede verwijzing in een van de twee genoeg. -/
@[artikel "7:655" 2, artikel "7:655" 3]
def Opgaveverloop.vrijgesteld (v : Opgaveverloop) (w : Gegevenswijziging) : Bool := match w.bron with
  | .wet | .regeling true => true
  | .cao | .regeling false => (laatsteStukken v.stukken w.ingang fun s => decide (s.vanaf < w.ingang) && s.noemt w.gegeven).any fun s => (match s.waar with | .verwijzing .. => true | _ => false) && s.geeft (v.bij s) w.gegeven
  | .anders => false

/-- Is het gegeven voor de wijziging al goed verstrekt, of had dat al gemoeten (lezing 16)? Bij een overeenkomst van voor 1 augustus 2022 is er zonder verzoek geen eerste opgave om op te wachten (lezing 12). -/
@[artikel "7:655" 3, artikel "7:655" 10]
def Opgaveverloop.eersteVoorbij (v : Opgaveverloop) (w : Gegevenswijziging) : Bool :=
  w.na.bestaand || (w.na.uiterlijk w.gegeven).any (· < w.ingang) || v.stukken.any fun s => decide (s.op ≤ w.ingang) && decide (s.vanaf < w.ingang) && s.geeft (v.bij s) w.gegeven

/-- Art. 7:655 lid 3: moet de werkgever deze wijziging opgeven? Alleen van een gegeven dat ervoor of erna nodig is, binnen dezelfde overeenkomst (lezing 18), en bij een overeenkomst van lid 10 alleen als zij op of na 1 augustus 2022 ingaat (lezing 12). -/
@[artikel "7:655" 1, artikel "7:655" 3, artikel "7:655" 5, artikel "7:655" 10]
def Opgaveverloop.moetMelden (v : Opgaveverloop) (w : Gegevenswijziging) : Bool :=
  w.na.overeenkomst.leden.contains 3 && v.echteWijzigingen.contains w && !(w.na.bestaand && decide (w.ingang < art7_655_lid10_inwerking)) &&
    ((v.toestand (w.ingang - 1)).nodig w.gegeven || w.na.nodig w.gegeven) && v.eersteVoorbij w && !v.vrijgesteld w

/-- Art. 7:655 lid 3: is deze wijziging op tijd opgegeven: "zo snel mogelijk, doch uiterlijk op de dag waarop de wijziging van kracht wordt"? Het stuk moet de goede ingangsdag noemen (`Opgavestuk.vanaf`). `w` is een van de wijzigingen van `v`. -/
@[artikel "7:655" 3]
def Opgaveverloop.voldaan (v : Opgaveverloop) (w : Gegevenswijziging) : Bool :=
  !v.moetMelden w || v.stukken.any fun s => decide (s.op ≤ min w.mogelijkOp w.ingang) && s.vanaf == w.ingang && v.meldt s w.gegeven

/-- Art. 7:655 lid 3 en 4: is deze wijziging voor dag `nu` ingegaan, had de werkgever haar moeten opgeven, en weet de werknemer het op die dag nog niet (lezing 10)? Een stuk dat te laat kwam, maar het gegeven goed meldt voor de ingangsdag of een dag erna, maakt er een eind aan. -/
@[artikel "7:655" 3, artikel "7:655" 4]
def Opgaveverloop.openstaand (v : Opgaveverloop) (w : Gegevenswijziging) (nu : Dag) : Bool :=
  v.moetMelden w && decide (w.ingang < nu) && !v.stukken.any fun s => decide (s.op ≤ nu) && decide (w.ingang ≤ s.vanaf) && decide (s.vanaf ≤ nu) && v.meldt s w.gegeven

/-! ## Schade (art. 7:655 lid 4) -/

/-- Staat dit in een opgave? Die is schriftelijk of elektronisch (lid 1); wat de werkgever zegt of wat in het contract staat, is geen opgave. Een opgave zonder goede handtekening is er wel een. -/
@[artikel "7:655" 1, artikel "7:655" 4]
def Gegevensplaats.inOpgave : Gegevensplaats → Bool
  | .opgave vorm | .verwijzing vorm _ _ => vorm != .mondeling
  | .overeenkomst _ => false

/-- Staan er op dag `nu` onjuiste mededelingen in een van de opgaven? -/
@[artikel "7:655" 4]
def Opgaveverloop.onjuisteOpgave (v : Opgaveverloop) (nu : Dag) : Bool := v.stukken.any fun s => decide (s.op ≤ nu) && s.waar.inOpgave && Opgavegegeven.alle.any (s.fout (v.bij s))

/-- Art. 7:655 lid 4: de schade die de werkgever moet vergoeden. Alleen schade die "daardoor" is veroorzaakt: `doorWeigeren` bij wie weigert terwijl hij op dag `nu` al in gebreke is met de eerste opgave of met een wijziging (lezing 10), `doorOnjuist` bij onjuiste mededelingen in een opgave. Schuld is niet nodig. -/
@[artikel "7:655" 3, artikel "7:655" 4, artikel "7:655" 5]
def Opgaveverloop.schade (v : Opgaveverloop) (nu : Dag) (weigert : Bool) (doorWeigeren doorOnjuist : Nat) : Nat :=
  if v.begin_.overeenkomst.leden.contains 4 then
    (if weigert && (!(v.tekort nu).isEmpty || v.wijzigingen.any (v.openstaand · nu)) then doorWeigeren else 0) + (if v.onjuisteOpgave nu then doorOnjuist else 0)
  else 0

/-! ## Wat er moet worden gemeld (art. 7:655 lid 3) -/

/-- Een wijziging van het loon op dag 100 van het voorbeeld, en een verwijzing naar de cao op dag `dag`. -/
def voorbeeldwijziging (b : Wijzigingsbron) (na : Opgavegeval := voorbeeldopgave) : Gegevenswijziging := { gegeven := .aanvangsloon, na := na, ingang := voorbeeldopgave.aanvang + 100, bron := b }
def voorbeeldverwijzing (dag : Nat) : Opgavestuk := { op := voorbeeldopgave.aanvang + dag, waar := .verwijzing (.papier true) true true }

/-- Een verloop met een wijziging. -/
def metWijziging (w : Gegevenswijziging) (stukken : List Opgavestuk) (g : Opgavegeval := voorbeeldopgave) : Opgaveverloop := ⟨g, [w], stukken⟩

/-- **Een nieuw loon moet er uiterlijk staan op de dag waarop het ingaat, en eerder als dat kon.** Wist de werkgever het tien dagen eerder, dan is de ingangsdag te laat. Mondeling telt niet. Ook een oud contract van voor 2022 is daarvan niet vrij. -/
theorem art7_655_lid3_wijziging : let d := voorbeeldopgave.aanvang + 100; let v (mogelijk : Dag) (s : Opgavestuk) := let w := { voorbeeldwijziging .anders with mogelijkOp := mogelijk }; (metWijziging w [s]).voldaan w; let op (dag : Dag) : Opgavestuk := { op := dag, vanaf := d }
    v d (op d) = true ∧ v d (op (d + 1)) = false ∧ v (d - 10) (op d) = false ∧ v (d - 10) (op (d - 10)) = true ∧ v (d + 5) (op (d + 5)) = false ∧ v d { op d with waar := .opgave .mondeling } = false ∧ v d { op d with vanaf := d + 1 } = false ∧
    (let oud := { voorbeeldopgave with aangegaan := Datum.nr ⟨2020, 1, 1⟩ }; let w := voorbeeldwijziging .anders oud; (metWijziging w [] oud).voldaan w = false) := by decide +kernel

/-- **Een cao-verhoging hoeft niet te worden gemeld als de opgave voor het loon naar de cao verwijst**, en anders wel. Voor een gegeven waarvoor lid 2 geen verwijzing toelaat, zoals de functie, helpt zij niet. Een wijziging van de wet, of van een regeling die zelf een wettelijk voorschrift is, hoeft nooit te worden gemeld (lezing 8). -/
theorem art7_655_lid3_cao : let v (b : Wijzigingsbron) (l : List Opgavestuk) := let w := voorbeeldwijziging b; (metWijziging w l).voldaan w; let verwijst := voorbeeldverwijzing 0; let eigen : Opgavestuk := { op := voorbeeldopgave.aanvang }
    v .cao [verwijst] = true ∧ v .cao [eigen] = false ∧ v .cao [] = false ∧ v .anders [verwijst] = false ∧ v .wet [] = true ∧ v (.regeling true) [] = true ∧ v (.regeling false) [] = false ∧ v (.regeling false) [verwijst] = true ∧
    (let w := { voorbeeldwijziging .cao with gegeven := .functie }; (metWijziging w [verwijst]).voldaan w = false) := by decide +kernel

/-- **Wie na de verwijzing zelf een bedrag opgeeft, moet een cao-verhoging weer melden, ook als dat bedrag fout was of de handtekening ontbrak** (lezing 15). Alleen iets zeggen verandert niets. Een stuk over de wijziging zelf telt hier niet: het gaat om wat ervoor was opgegeven. -/
theorem art7_655_lid3_laatsteStuk : let v (s : Opgavestuk) := let w := voorbeeldwijziging .cao; (metWijziging w [voorbeeldverwijzing 0, s]).vrijgesteld w; let eigen : Opgavestuk := { op := voorbeeldopgave.aanvang + 50 }
    v eigen = false ∧ v { eigen with onjuist := [.aanvangsloon] } = false ∧ v { eigen with waar := .opgave (.papier false) } = false ∧ v { eigen with waar := .overeenkomst true } = false ∧ v { eigen with waar := .opgave .mondeling } = true ∧ v { eigen with waar := .overeenkomst false } = true ∧
    v { eigen with gegevens := [.functie] } = true ∧ v { eigen with op := voorbeeldopgave.aanvang + 101 } = true ∧ v { eigen with op := voorbeeldopgave.aanvang + 100, vanaf := voorbeeldopgave.aanvang + 100, onjuist := [.aanvangsloon] } = true := by decide +kernel

/-- **Gelden twee stukken vanaf dezelfde dag, dan telt het stuk dat de werknemer het laatst kreeg, hoe de lijst ook is geordend.** -/
theorem art7_655_lid3_zelfdeVanaf : let d := voorbeeldopgave.aanvang; let w := voorbeeldwijziging .cao; let v (l : List Opgavestuk) := (metWijziging w l).vrijgesteld w; let verwijst (op : Nat) := { voorbeeldverwijzing op with vanaf := d + 60 }; let eigen (op : Nat) : Opgavestuk := { op := d + op, vanaf := d + 60 }
    v [verwijst 40, eigen 50] = false ∧ v [eigen 50, verwijst 40] = false ∧ v [verwijst 50, eigen 40] = true ∧ v [eigen 40, verwijst 50] = true := by decide +kernel

/-- Precies de gegevens die `g` nodig heeft, op papier op dag `op`. -/
def precies (g : Opgavegeval) (op : Dag) : Opgavestuk := { op := op, gegevens := Opgavegegeven.alle.filter g.nodig }

/-- **Kwamen de verwijzing en een eigen bedrag op dezelfde dag, dan telt de verwijzing**, hoe de lijst ook is geordend (lezing 15). -/
theorem art7_655_lid3_gelijkeStukken : let w := voorbeeldwijziging .cao; let v (l : List Opgavestuk) := (metWijziging w l).vrijgesteld w; let eigen : Opgavestuk := { op := voorbeeldopgave.aanvang }
    v [eigen, voorbeeldverwijzing 0] = true ∧ v [voorbeeldverwijzing 0, eigen] = true ∧ v [eigen, eigen] = false := by decide +kernel

/-- **Wat voor de eerste werkdag klopte, blijft kloppen.** Dertig dagen ervoor was het contract tijdelijk, en dat stond er ook. Wordt het tien dagen voor het begin vast, dan was die opgave niet onjuist, maar de wijziging moet wel worden gemeld. Zei de werkgever toen al "vast", dan was dat onjuist. -/
theorem art7_655_lid3_voorAanvang : let d := voorbeeldopgave.aanvang; let tijdelijk := { voorbeeldopgave with overeenkomst := .arbeid .bepaald, aangegaan := d - 30, aanvang := d }; let vast := { tijdelijk with overeenkomst := .arbeid .onbepaald }; let w := { voorbeeldwijziging .anders vast with gegeven := .onbepaaldeTijd, ingang := d - 10 }
    let v (b : Bool) := metWijziging w [{ op := d - 30, antwoorden := [(.onbepaaldeTijd, b)] }] tijdelijk
    (v false).onjuisteOpgave d = false ∧ (v true).onjuisteOpgave d = true ∧ (v false).moetMelden w = true ∧ (v false).openstaand w (d - 9) = true ∧ (metWijziging w [] tijdelijk).moetMelden w = false := by decide +kernel

/-- **Wie laat is, hoeft alleen te geven wat dan nog nodig is** (lezing 17). Werd het contract op dag 40 vast, dan hoeft in de eerste opgave van dag 50 geen einddatum; daarmee is ook de wijziging gemeld. Op dag 39 ontbrak die datum nog wel. -/
theorem art7_655_lid3_laatEnKort : let d := voorbeeldopgave.aanvang; let tijdelijk := { voorbeeldopgave with overeenkomst := .arbeid .bepaald }; let w := { voorbeeldwijziging .anders with gegeven := .eindeOfDuur, ingang := d + 40 }; let v := metWijziging w [precies voorbeeldopgave (d + 50)] tijdelijk
    (precies voorbeeldopgave (d + 50)).gegevens.contains .eindeOfDuur = false ∧ v.tekort (d + 50) = [] ∧ v.openstaand w (d + 50) = false ∧ v.openstaand w (d + 49) = true ∧ (v.tekort (d + 39)).contains .eindeOfDuur = true ∧ (v.tekort (d + 49)).contains .eindeOfDuur = false ∧ (v.tekort (d + 49)).contains .functie = true := by decide +kernel

/-- **Wordt een tijdelijk contract vast, dan is een brief die dat zegt genoeg**: de einddatum vervalt daarmee ook. Een brief over iets anders, of een die nog bepaalde tijd noemt, meldt dat niet. -/
theorem art7_655_lid3_tijdelijkNaarVast : let d := voorbeeldopgave.aanvang; let tijdelijk := { voorbeeldopgave with overeenkomst := .arbeid .bepaald }; let w := { voorbeeldwijziging .anders with gegeven := .eindeOfDuur, ingang := d + 100 }
    let m (brief : Opgavestuk) := let v := metWijziging w [precies tijdelijk d, brief] tijdelijk; (v.moetMelden w, v.voldaan w); let b (x : Opgavegegeven) : Opgavestuk := { op := d + 100, gegevens := [x] }
    m { b .onbepaaldeTijd with antwoorden := [(.onbepaaldeTijd, true)] } = (true, true) ∧ m { b .onbepaaldeTijd with antwoorden := [(.onbepaaldeTijd, false)] } = (true, false) ∧ m (b .functie) = (true, false) := by decide +kernel

/-- **Worden de werktijden voorspelbaar, dan zegt een volledige opgave zonder dagen en uren dat die vervallen.** Ontbreekt er iets anders, of blijven de tijden onvoorspelbaar, dan is dat niet gemeld. -/
theorem art7_655_lid3_voorspelbaar : let d := voorbeeldopgave.aanvang; let g (o : Bool) := { voorbeeldopgave with werktijd := { onvoorspelbaar := o } }; let eerst := { precies (g true) d with vensters := [⟨.donderdag, 540, 1020⟩] }
    let m (na : Bool) (nieuw : Opgavestuk) := let w := { voorbeeldwijziging .anders (g na) with gegeven := .dagenEnUren }; let v := metWijziging w [eerst, nieuw] (g true); (v.moetMelden w, v.voldaan w); let p (b : Bool) := precies (g b) (d + 100)
    m false (p false) = (true, true) ∧ m false { p false with gegevens := (p false).gegevens.erase .normaleArbeidstijd } = (true, false) ∧ m true (p true) = (true, false) := by decide +kernel

/-- **Een wijziging van voor 1 augustus 2022 hoeft bij een overeenkomst van toen niet te worden gemeld**; daarvoor moet de werknemer om de gegevens vragen (lid 10). Vanaf die dag wel. -/
theorem art7_655_lid10_oudeWijziging : let g := { voorbeeldopgave with aangegaan := Datum.nr ⟨2020, 1, 1⟩, aanvang := Datum.nr ⟨2020, 1, 1⟩ }; let m (ingang : Datum) := let w := { voorbeeldwijziging .anders g with ingang := ingang.nr }; (metWijziging w [{ op := Datum.nr ⟨2020, 1, 1⟩ }] g).moetMelden w
    m ⟨2022, 7, 31⟩ = false ∧ m ⟨2022, 8, 1⟩ = true := by decide +kernel

/-- **Een vervroegd vertrek wist de plicht niet uit.** Het vertrek van dag 50 wordt op dag 40 naar die dag zelf gehaald, en over het buitenland was nooit iets gegeven: vanaf dag 41 is de werkgever in gebreke. Was er voor de wijziging geen reis, dan gaat het alleen om het melden van de wijziging; was die er alleen de dag ervoor, dan is dat genoeg. Komt er op de uiterste dag van de eerste opgave een proeftijd bij, dan hoort die er die dag nog in. -/
theorem art7_655_lid3_vervroegdVertrek : let d := voorbeeldopgave.aanvang; let g (n vertrek : Nat) := { voorbeeldopgave with dagenBuitenNederland := n, vertrek := some (d + vertrek) }; let w := { voorbeeldwijziging .anders (g 60 40) with gegeven := .landEnDuur, ingang := d + 40 }
    let t (n dag : Nat) := ((metWijziging w [] (g n 50)).tekort (d + dag)).contains .huisvesting
    t 60 40 = false ∧ t 60 41 = true ∧ t 21 41 = false ∧ (metWijziging w [] (g 21 50)).moetMelden w = true ∧ ((Opgaveverloop.mk (g 21 50) [{ w with na := g 60 50, ingang := d + 39 }, w] []).tekort (d + 41)).contains .huisvesting = true ∧
    (let p (dag : Nat) := ((metWijziging { voorbeeldwijziging .anders { voorbeeldopgave with proeftijd := true } with gegeven := .proeftijd, ingang := d + dag } []).tekort (d + 9)).contains .proeftijd; p 7 = true ∧ p 8 = false) := by decide +kernel

/-- **Van opdracht naar loondienst is geen wijziging, maar een nieuwe overeenkomst** (lezing 18): in dit verloop is er niets te melden en geen schade, niet voor de ondernemer en niet voor de oppas. In het verloop van de nieuwe overeenkomst is de werkgever na een week in gebreke. -/
theorem art7_655_lid3_nieuweOvereenkomst : let d := voorbeeldopgave.aanvang; let los (bedrijf : Bool) := { voorbeeldopgave with overeenkomst := .gewoon ⟨.werk .dienst false .onbepaald, .geld⟩ true bedrijf }; let w := voorbeeldwijziging .anders; let s (bedrijf : Bool) := let v := metWijziging w [precies (los bedrijf) d] (los bedrijf); (v.moetMelden w, v.schade (d + 200) true 10000 500)
    s true = (false, 0) ∧ s false = (false, 0) ∧ (Opgaveverloop.mk voorbeeldopgave [] []).schade (d + 8) true 10000 500 = 10000 := by decide +kernel

/-- **Alleen wat in de opgave hoort, hoeft te worden gemeld.** Wordt de huisvesting voor een reis van drie weken anders, dan niet; was de reis langer dan vier weken, of wordt zij dat, dan wel. -/
theorem art7_655_lid3_alleenNodig : let m (voor na : Nat) := let g (n : Nat) := { voorbeeldopgave with dagenBuitenNederland := n, vertrek := some (voorbeeldopgave.aanvang + 50) }; let w := { voorbeeldwijziging .anders (g na) with gegeven := .huisvesting }; let v := metWijziging w [] (g voor); (v.moetMelden w, v.voldaan w, v.openstaand w (w.ingang + 1))
    m 21 21 = (false, true, false) ∧ m 60 60 = (true, false, true) ∧ m 60 21 = (true, false, true) ∧ m 21 60 = (true, false, true) := by decide +kernel

/-- **Ook een gegeven dat maar een dag in de opgave hoorde, telt**: was de reis op de dag voor de wijziging langer dan vier weken, dan moet worden gemeld dat zij korter wordt. -/
theorem art7_655_lid3_dagErvoor : let d := voorbeeldopgave.aanvang; let g (n : Nat) := { voorbeeldopgave with dagenBuitenNederland := n, vertrek := some (d + 50) }; let w (dag n : Nat) := { voorbeeldwijziging .anders (g n) with gegeven := .huisvesting, ingang := d + dag }
    (Opgaveverloop.mk (g 21) [w 99 60, w 100 21] []).moetMelden (w 100 21) = true ∧ (Opgaveverloop.mk (g 21) [w 98 60, w 99 21, w 100 21] []).moetMelden (w 100 21) = false := by decide +kernel

/-- **Wanneer de eerste opgave voorbij is** (lezing 16). Op de uiterste dag zelf kan het nieuwe gegeven nog in de eerste opgave; de dag erna niet meer. Een stuk over de oude toestand telt ook als het op de dag van de wijziging komt; een stuk over de nieuwe toestand, of over iets anders, is geen eerdere opgave. Is er nog geen dag van vertrek,
dan hoeft over het buitenland nog niets. -/
theorem art7_655_lid3_eersteVoorbij : let d := voorbeeldopgave.aanvang; let m (dag : Nat) (l : List Opgavestuk) := let w := { voorbeeldwijziging .anders with ingang := d + dag }; (metWijziging w l).eersteVoorbij w
    m 7 [] = false ∧ m 8 [] = true ∧ m 3 [{ op := d + 3, vanaf := d }] = true ∧ m 3 [{ op := d + 4, vanaf := d }] = false ∧ m 3 [{ op := d + 3 }] = false ∧ m 3 [{ op := d, gegevens := [.functie] }] = false ∧
    (let w := { voorbeeldwijziging .anders { voorbeeldopgave with dagenBuitenNederland := 60 } with gegeven := .huisvesting }; (metWijziging w []).eersteVoorbij w = false) := by decide +kernel

/-- **Verandert het loon al op de derde dag, dan hoort het nieuwe loon in de eerste opgave, binnen de gewone week** (lezing 16). Was het loon al opgegeven, dan moet de wijziging er op de derde dag zijn. Na de week is de werkgever in beide gevallen in gebreke. Komt de eerste opgave pas na de wijziging, dan is het nieuwe antwoord goed en het oude fout (lezing 17). -/
theorem art7_655_lid3_voorEersteOpgave : let d := voorbeeldopgave.aanvang; let w := { voorbeeldwijziging .anders with ingang := d + 3 }; let v (l : List Opgavestuk) := metWijziging w l
    (v []).moetMelden w = false ∧ (v [{ op := d }]).moetMelden w = true ∧ (v [{ op := d }]).openstaand w (d + 4) = true ∧ (v []).openstaand w (d + 4) = false ∧ ((v []).tekort (d + 7)).contains .aanvangsloon = false ∧ ((v []).tekort (d + 8)).contains .aanvangsloon = true ∧
    (let vast := { voorbeeldwijziging .anders with gegeven := .onbepaaldeTijd, ingang := d + 40 }; let laat (b : Bool) : Opgaveverloop := metWijziging vast [{ op := d + 50, antwoorden := [(.onbepaaldeTijd, b)] }] { voorbeeldopgave with overeenkomst := .arbeid .bepaald }
      (laat true).tekort (d + 50) = [] ∧ (laat false).tekort (d + 50) = [.onbepaaldeTijd] ∧ (laat true).openstaand vast (d + 50) = false ∧ (laat false).openstaand vast (d + 50) = true) := by decide +kernel

/-- **Een wijziging die vooraf wordt gemeld, moet kloppen op de dag waarop zij ingaat.** Het loon zonder werk was zes maanden uitgesloten; vanaf 1 juli 2026 is het geen oproepovereenkomst meer. Wie dat op 20 juni meldt, doet het goed; wie dan zegt dat het er vanaf 1 juli nog een is, niet, ook al is het op 20 juni zelf nog waar. -/
theorem art7_655_lid3_vooraf : let g : Opgavegeval := { aangegaan := Datum.nr ⟨2026, 1, 1⟩, werktijd := { uren := .eenAantal (.dagen 7) false, uitsluiting := some (.gewoon { contract := { van := Datum.nr ⟨2026, 1, 1⟩ } }) } }; let juli := Datum.nr ⟨2026, 7, 1⟩
    let s (b : Bool) : Opgavestuk := { op := juli - 11, vanaf := juli, antwoorden := [(.oproepovereenkomst, b)] }; let w : Gegevenswijziging := { gegeven := .oproepovereenkomst, na := g, ingang := juli, mogelijkOp := juli - 11 }; let v (b : Bool) := (metWijziging w [s b] g).voldaan w
    v false = true ∧ v true = false ∧ (s true).fout g .oproepovereenkomst = true ∧ ({ s true with vanaf := juli - 11 } : Opgavestuk).fout g .oproepovereenkomst = false := by decide +kernel

/-! ## Hoeveel schade (art. 7:655 lid 4) -/

/-- **Weigeren of onwaarheid opschrijven kost de werkgever de schade, allebei apart.** Wie alleen laat is, weigert nog niet; wie op tijd is maar een fout maakt, betaalt ook zonder opzet. -/
theorem art7_655_lid4_schadevergoeding : let g := voorbeeldopgave; let d := g.aanvang; let fout : Opgavestuk := { op := d, antwoorden := [(.oproepovereenkomst, true)] }; let s (g : Opgavegeval) (l : List Opgavestuk) (dag : Nat) (w : Bool) := ({ begin_ := g, stukken := l } : Opgaveverloop).schade (d + dag) w 10000 500
    s g [] 8 true = 10000 ∧ s g [] 7 true = 0 ∧ s g [] 8 false = 0 ∧ s g [fout] 7 false = 500 ∧ s g [fout] 31 true = 10500 ∧ s g [{ op := d }] 31 true = 0 ∧ s { g with overeenkomst := .gewoon ⟨.werk .dienst false .onbepaald, .geld⟩ true true } [fout] 31 true = 0 := by decide +kernel

/-- **Een leugen aan de telefoon is geen onjuiste opgave.** Het moet op papier of elektronisch staan, ook bij een verwijzing naar de cao; dat de handtekening ontbreekt, redt de werkgever niet. Een fout in het contract zelf valt ook buiten dit lid. -/
theorem art7_655_lid4_mondeling : let d := voorbeeldopgave.aanvang; let s (w : Gegevensplaats) := ({ begin_ := voorbeeldopgave, stukken := [{ op := d, waar := w, onjuist := [.aanvangsloon] }] } : Opgaveverloop).schade d false 10000 500
    s (.opgave .mondeling) = 0 ∧ s (.verwijzing .mondeling true true) = 0 ∧ s (.overeenkomst true) = 0 ∧ s (.opgave (.papier true)) = 500 ∧ s (.opgave (.papier false)) = 500 ∧ s (.verwijzing (.papier true) true true) = 500 ∧ s (.opgave (.elektronisch none true true true true)) = 500 := by decide +kernel

/-- Een volledige eerste opgave van het voorbeeld, waarin alleen de verwijzing voor het loon kan verschillen. -/
def voorbeeldeersteopgave : Opgavestuk := { op := voorbeeldopgave.aanvang }

/-- **Ook wie een loonsverlaging verzwijgt of verkeerd opgeeft, betaalt de schade.** Zij gaat in op dag `d + 100`: weigeren telt vanaf de dag erna, ook als de werkgever haar al op dag 90 had kunnen melden (lezing 10). Staat zij er goed in, ook al is het te laat, dan is er daarna niets meer te weigeren. -/
theorem art7_655_lid4_wijziging : let d := voorbeeldopgave.aanvang; let s (b : Wijzigingsbron) (l : List Opgavestuk) (dag : Nat) (weigert : Bool) := (metWijziging (voorbeeldwijziging b) (voorbeeldeersteopgave :: l)).schade (d + dag) weigert 10000 500; let nieuw (op : Nat) : Opgavestuk := { op := d + op, gegevens := [.aanvangsloon] }
    s .anders [] 100 true = 0 ∧ s .anders [] 101 true = 10000 ∧ s .anders [] 101 false = 0 ∧ s .anders [nieuw 100] 101 true = 0 ∧ s .anders [nieuw 105] 104 true = 10000 ∧ s .anders [nieuw 105] 105 true = 0 ∧ s .anders [{ nieuw 100 with onjuist := [.aanvangsloon] }] 101 true = 10500 ∧
    s .cao [] 101 true = 10000 ∧ s .wet [] 101 true = 0 ∧
    (let w := { voorbeeldwijziging .anders with mogelijkOp := d + 90 }; let v := metWijziging w [voorbeeldeersteopgave]; v.schade (d + 100) true 10000 500 = 0 ∧ v.schade (d + 101) true 10000 500 = 10000) := by decide +kernel

/-- **Bij meer wijzigingen telt alles wat de werknemer al kreeg.** Eerst een eigen bedrag, op dag 50 een verwijzing naar de cao en op dag 100 een cao-verhoging: niets te melden. Eerst een verwijzing, op dag 50 een eigen bedrag en dan de verhoging: die moet worden gemeld. De volgorde van de lijst maakt niet uit. -/
theorem art7_655_lid4_meerWijzigingen : let d := voorbeeldopgave.aanvang; let los (s : Opgavestuk) : Opgavestuk := { s with gegevens := [.aanvangsloon] }; let w50 := { voorbeeldwijziging .anders with ingang := d + 50 }
    let rest : Opgavestuk := { voorbeeldeersteopgave with gegevens := Opgavegegeven.alle.filter (· != .aanvangsloon) }; let eigen (dag : Nat) := los { op := d + dag }; let naarCao (dag : Nat) := los (voorbeeldverwijzing dag); let s (l : List Opgavestuk) := (Opgaveverloop.mk voorbeeldopgave [w50, voorbeeldwijziging .cao] l).schade (d + 101) true 10000 500
    s [rest, eigen 0, naarCao 50] = 0 ∧ s [naarCao 50, eigen 0, rest] = 0 ∧ s [rest, naarCao 0, eigen 50] = 10000 ∧ s [eigen 50, rest, naarCao 0] = 10000 ∧ s [rest, naarCao 0, eigen 50, eigen 100] = 0 ∧ s [rest, naarCao 0] = 10000 := by decide +kernel

/-! ## Bedingen en benadeling (art. 7:655 lid 9 en 11) -/

/-- Art. 7:655 lid 9: "Een beding in strijd met dit artikel is nietig", ook bij de overeenkomsten van lid 5 (lezing 9). Wie de werknemer meer of eerder informeert, handelt niet in strijd. -/
@[artikel "7:655" 5, artikel "7:655" 9]
def art7_655_lid9_dwang (o : Opgaveovereenkomst) : Arbeidsdwang := if o.leden.contains 9 then .tenNadeleAlleen [] (some .nietig) else .regelend

/-- **"U krijgt geen opgave" is nietig, waar het ook staat**, ook bij de oppas zonder dienstverband; bij de loonstrook is zo'n beding alleen vernietigbaar (art. 7:626 lid 5). Met een zzp'er die een bedrijf heeft, mag het. -/
theorem art7_655_lid9_nietig (b : Afspraakbron) : let g (o : Opgaveovereenkomst) := (art7_655_lid9_dwang o).beding b true; let los (bedrijf : Bool) : Opgaveovereenkomst := .gewoon ⟨.werk .dienst false .onbepaald, .geld⟩ true bedrijf
    g (.arbeid .onbepaald) = .nietig ∧ g (los false) = .nietig ∧ g (.vooraf true .onbepaald) = .nietig ∧ g (los true) = .geldig ∧ (art7_655_lid9_dwang (.arbeid .onbepaald)).beding b false = .geldig ∧ art7_626_dwang.beding b true = .vernietigbaar := by cases b <;> decide

/-- Art. 7:655 lid 11: geen benadeling omdat de werknemer "de in dit artikel aan hem toegekende rechten geldend maakt, ter zake bijstand heeft verleend of een klacht hierover heeft ingediend". Alleen voor een werknemer (lezing 9). -/
@[artikel "7:655" 5, artikel "7:655" 11]
def art7_655_lid11 (o : Opgaveovereenkomst) : Benadelingsverbod := ⟨none, if o.leden.contains 11 then [.beroep, .bijstand, .klacht] else []⟩

/-- **Vragen om je opgave mag je baan niet kosten**, uit welk lid het recht ook komt. Dezelfde woorden staan in art. 7:628b lid 4. De oppas zonder dienstverband heeft in onze lezing wel recht op de opgave, maar niet op deze bescherming. -/
theorem art7_655_lid11_bescherming (o : Opkomen) (d : Werkduur) (h : d.zekereTijd = true) : (art7_655_lid11 (.arbeid d)).overtreden true [o] = true ∧ (art7_655_lid11 (.arbeid d)).overtreden true [] = false ∧ (art7_655_lid11 (.arbeid d)).overtreden false [o] = false ∧ art7_655_lid11 (.arbeid d) = art7_628b_lid4 ∧
    (art7_655_lid11 (.gewoon ⟨.werk .dienst false d, .geld⟩ true false)).overtreden true [o] = false := by
  rcases o with ⟨_ | _ | _, _, _⟩ <;> cases d <;> first | exact absurd h (by decide) | exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Verbanden met art. 7:626 en 7:628b -/

/-- De dagen en uren die op dag `dag` gelden volgens het laatste stuk dat ze goed opgeeft. Een later stuk dat niet goed is, verandert ze niet. -/
@[artikel "7:655" 1, artikel "7:628b" 2]
def Opgavegeval.vensters (g : Opgavegeval) (stukken : List Opgavestuk) (dag : Dag) : List Referentievenster := (laatsteStukken stukken dag (·.geeft g .dagenEnUren)).flatMap (·.vensters)

/-- Art. 7:628b lid 2: kan de werknemer vanaf minuut `begin_` zoveel minuten tot werk worden verplicht? Alleen op de dagen en uren "bedoeld in artikel 655, lid 1, onder i, onder 2°", dus die hem goed zijn opgegeven (lezing 13). -/
@[artikel "7:628b" 2, artikel "7:655" 1]
def Opgavegeval.kanVerplicht (g : Opgavegeval) (stukken : List Opgavestuk) (begin_ duur : Nat) : Bool := art7_628b_lid2_kanVerplicht g.werktijd (g.vensters stukken (begin_ / 1440)) begin_ duur

/-- **Zonder opgave van de dagen en uren hoeft wie onvoorspelbaar werkt, niet te komen.** Zijn donderdag 9 tot 17 uur opgegeven, dan kan hij daarbinnen worden verplicht. Mondeling telt niet, een schriftelijk contract wel. Nieuwe uren gelden vanaf hun dag. Dag 10 en 17 zijn een donderdag. Bij voorspelbare tijden zegt art. 7:628b niets. -/
theorem art7_628b_lid2_opgave : let g : Opgavegeval := { aangegaan := 1, werktijd := { onvoorspelbaar := true } }; let s (w : Gegevensplaats) : Opgavestuk := { op := 2, waar := w, vensters := [⟨.donderdag, 540, 1020⟩] }; let k (l : List Opgavestuk) (d : Dag) := g.kanVerplicht l (tijdstip d 9) 240
    k [] 10 = false ∧ k [s (.opgave (.papier true))] 10 = true ∧ k [s (.opgave .mondeling)] 10 = false ∧ k [s (.overeenkomst true)] 10 = true ∧ k [s (.overeenkomst false)] 10 = false ∧ k [{ s (.opgave (.papier true)) with op := 10, vanaf := 10 }] 10 = true ∧ k [{ s (.opgave (.papier true)) with op := 11 }] 10 = false ∧
    (let nieuw : Opgavestuk := { op := 3, vensters := [⟨.vrijdag, 540, 1020⟩], vanaf := 14 }; k [nieuw, s (.opgave (.papier true))] 10 = true ∧ k [nieuw, s (.opgave (.papier true))] 17 = false ∧ k [nieuw, s (.opgave (.papier true))] 18 = true) ∧
    { g with werktijd := {} }.kanVerplicht [] (tijdstip 10 9) 240 = true := by decide +kernel

/-- **Een opgave zonder een enkele dag of uur is geen opgave daarvan**: de werkgever blijft in gebreke. Bij een contract van voor 1 augustus 2022 is hij zonder verzoek niet in gebreke, maar hij kan de werknemer ook dan niet verplichten (lezing 13). -/
theorem art7_655_lid1_legeUren : let g : Opgavegeval := { voorbeeldopgave with werktijd := { onvoorspelbaar := true } }; let d := g.aanvang; let oud := { g with aangegaan := Datum.nr ⟨2020, 1, 1⟩ }
    g.tekort [{ op := d, antwoorden := [(.oproepovereenkomst, true)] }] (d + 31) = [.dagenEnUren] ∧ g.tekort [{ op := d, vensters := [⟨.donderdag, 540, 1020⟩] }] (d + 31) = [] ∧ oud.tekort [] (d + 31) = [] ∧ oud.kanVerplicht [] (tijdstip (d + 3) 9) 240 = false ∧
    oud.kanVerplicht [{ op := d, vensters := [⟨.donderdag, 540, 1020⟩] }] (tijdstip (d + 3) 9) 240 = true := by decide +kernel

/-- **De opgave en de loonstrook moeten hetzelfde zeggen over oproep** (onderdeel o en art. 7:626 lid 2): een strook met een ander antwoord dan dat van onderdeel o voldoet niet. **Over de vaste baan vragen zij iets anders**: onderdeel n alleen of zij voor onbepaalde tijd is, de strook ook of zij schriftelijk is aangegaan. -/
theorem art7_655_naast7_626 (g : Opgavegeval) (op : Dag) (b schriftelijk : Bool) :
    (art7_626_voldaan none { voorbeeldstrook with oproep := g.werktijd.oproep op } (some ({ voorbeeldstrook with oproep := b }, fun _ => true, .schriftelijk)) = true ↔ g.antwoord op .oproepovereenkomst = some b) ∧
    (art7_626_lid2_vast g.overeenkomst.duur schriftelijk = true ↔ g.antwoord op .onbepaaldeTijd = some true ∧ schriftelijk = true) := by
  refine ⟨?_, by simp [art7_626_lid2_vast, Opgavegeval.antwoord]⟩
  simp only [Opgavegeval.antwoord, Option.some.injEq]
  cases g.werktijd.oproep op <;> cases b <;> decide

end Wetgeving.BurgerlijkWetboek

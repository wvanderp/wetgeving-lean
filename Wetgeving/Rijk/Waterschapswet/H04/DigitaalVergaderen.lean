import Basis.VerkeerdeVerwijzing
import Basis.Looptijd
import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.Waterschapswet.H04.Vergadering

/-!
# Waterschapswet, het nieuwe art. 37: digitaal vergaderen vanaf 1 januari 2027

Bron: Wet digitaal vergaderen decentrale overheden, art. III (Stb. 2026, 409); inwerkingtreding op 1 januari 2027 (Stb. 2026, 475).
<https://zoek.officielebekendmakingen.nl/stb-2026-409.html>

**Dit geldt nog niet.** Het Basiswettenbestand toont art. 37 nog als vervallen. De wet voegt in art. 35 ook een nieuw lid 2 in; lid 2 tot en met 5 worden dan lid 3 tot en met 6. Een nieuw artikel krijgt hier het nummer dat het in 2027 heeft.
-/

namespace Wetgeving.Waterschapswet

/-- De dag waarop het nieuwe art. 37 en het nieuwe art. 35 lid 2 in werking treden. -/
@[artikel "37"]
def art37_inwerking : Datum := ⟨2027, 1, 1⟩

/-- Wat een digitale vergadering niet kan behandelen (art. 37 lid 1), en wat dichtbij ligt maar wel kan. -/
@[artikel "37" 1]
inductive Art37_Onderwerp where
  /-- a: benoeming of herbenoeming van de voorzitter (art. 46), of een aanbeveling tot zijn ontslag. -/
  | voorzittersbenoeming
  /-- b: de eed of belofte van art. 34, 50 en 51e: bestuurslid, voorzitter en ombudsman. -/
  | eed (e : Eedplichtige)
  /-- De eerste vergadering in nieuwe samenstelling; art. 37 noemt haar niet. -/
  | eersteVergadering
  | ander
  deriving DecidableEq, Repr

/-- Art. 37 lid 1: kan het onderwerp digitaal? De eed van een rekenkamerlid (art. 51ag) staat niet in de lijst. -/
@[artikel "37" 1]
def Art37_Onderwerp.kanDigitaal : Art37_Onderwerp → Bool
  | .voorzittersbenoeming => false
  | .eed e => e == .rekenkamerlid
  | .eersteVergadering | .ander => true

/-- Een digitale vergadering van het algemeen bestuur (art. 37 en 35 lid 2, nieuw). Tijden in uren vanaf een vast begin. -/
@[artikel "37" 1, artikel "37" 2, artikel "37" 3]
structure DigitaleVergadering where
  /-- Art. 37 lid 1. -/
  fysiekVerhinderd : Bool
  nietUitTeStellen : Bool
  /-- Lid 2: wanneer openbaar is gemaakt dat de vergadering digitaal is. -/
  aangekondigd : Nat
  aanvang : Nat
  /-- Art. 35 lid 2 (nieuw): het publiek kan gelijktijdig in beeld en geluid meekijken. -/
  teVolgen : Bool
  onderwerpen : List Art37_Onderwerp
  /-- Lid 3 onder a: ieder lid, de voorzitter en de secretaris hebben toegang. -/
  allenToegang : Bool
  /-- Lid 3 onder b: ieder doet mee via een eigen apparaat. -/
  eigenApparaat : Bool
  /-- Lid 3 onder c: de leden zijn herkenbaar in beeld en geluid. -/
  herkenbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 37 lid 1–3 en 35 lid 2 (nieuw): voldoet de vergadering, en mag zij worden geopend? -/
@[artikel "37" 1, artikel "37" 2, artikel "37" 3]
def DigitaleVergadering.voldoet (v : DigitaleVergadering) : Bool :=
  v.fysiekVerhinderd && v.nietUitTeStellen && decide (v.aangekondigd + 6 ≤ v.aanvang) && v.teVolgen && v.onderwerpen.all (·.kanDigitaal) && v.allenToegang && v.eigenApparaat && v.herkenbaar

/-- Mag het algemeen bestuur op deze dag zo vergaderen? -/
@[artikel "37" 1]
def DigitaleVergadering.toegestaan (v : DigitaleVergadering) (op : Datum) : Bool := decide (art37_inwerking.nr ≤ op.nr) && v.voldoet

/-- **Het algemeen bestuur kan nu nog niet digitaal vergaderen**; vanaf 1 januari 2027 beslissen alleen de eisen van het artikel. Raad en provinciale staten volgen dezelfde dag. -/
theorem art37_nogNiet (v : DigitaleVergadering) : v.toegestaan peildatum = false ∧ v.toegestaan ⟨2026, 12, 31⟩ = false ∧ v.toegestaan ⟨2027, 1, 1⟩ = v.voldoet ∧ Gemeentewet.art19a_inwerking = some art37_inwerking := by
  have h1 : decide (art37_inwerking.nr ≤ peildatum.nr) = false := by decide +kernel
  have h2 : decide (art37_inwerking.nr ≤ (⟨2026, 12, 31⟩ : Datum).nr) = false := by decide +kernel
  have h3 : decide (art37_inwerking.nr ≤ (⟨2027, 1, 1⟩ : Datum).nr) = true := by decide +kernel
  simp only [DigitaleVergadering.toegestaan, h1, h2, h3, Bool.false_and, Bool.true_and, true_and]; rfl

/-- Elke eis telt; vijf uur vooraf aankondigen is te laat. -/
theorem art37_elkeEis (f n t a b h : Bool) : (DigitaleVergadering.mk f n 10 16 t [] a b h).voldoet = (f && n && t && a && b && h) ∧ (DigitaleVergadering.mk true true 10 15 true [] true true true).voldoet = false ∧
    (DigitaleVergadering.mk true true 0 6 true [.ander, .voorzittersbenoeming] true true true).voldoet = false := by
  refine ⟨?_, by decide, by decide⟩
  cases f <;> cases n <;> cases t <;> cases a <;> cases b <;> cases h <;> decide

/-- **De lijst van wat niet digitaal kan is hier korter dan bij gemeenten**: een rekenkamerlid kan zijn eed digitaal afleggen, en een nieuw gekozen bestuur kan digitaal beginnen. De eed van de voorzitter, die wel in de lijst staat, wordt juist nooit in
een vergadering afgelegd maar bij de commissaris van de Koning. -/
theorem art37_onderwerpen : [Eedplichtige.bestuurslid, .voorzitter, .rekenkamerlid, .ombudsman].map (fun e => (Art37_Onderwerp.eed e).kanDigitaal) = [false, false, true, false] ∧ Art37_Onderwerp.eersteVergadering.kanDigitaal = true ∧
    Art37_Onderwerp.voorzittersbenoeming.kanDigitaal = false ∧ Eedplichtige.voorzitter.bij = .commissarisVanDeKoning ∧ (Gemeentewet.ElektronischeVergadering.mk true true 0 6 true [.eersteVergadering]).voldoet = false := by decide

/-- Art. 35 lid 2 (nieuw) sluit art. 35 lid 3 en 4 (nieuw), over gesloten deuren, niet uit: kan een digitale vergadering besloten worden? -/
@[artikel "35" 2, artikel "37"]
def digitaalBesloten (deurenDicht bestuurBeslist : Bool) : Bool := art35_besloten deurenDicht bestuurBeslist

/-- **Een waterschap kan digitaal achter gesloten deuren vergaderen, een gemeenteraad niet.** De Gemeentewet zet de regels over gesloten deuren uit voor een digitale vergadering (art. 19a lid 3); de Waterschapswet doet dat niet. Er staat dan ook
geheimhouding op, terwijl de vergadering volgens lid 2 openbaar te volgen moet zijn. -/
theorem digitaalBesloten_kan (d b o : Bool) : digitaalBesloten true true = true ∧ art35_lid4_geheimhouding (digitaalBesloten true true) false = true ∧ Gemeentewet.vergaderingBesloten true d b = false ∧ digitaalBesloten d b = (d && b) ∧
    art35_lid4_geheimhouding (digitaalBesloten d b) o = (d && b && !o) := by cases d <;> cases b <;> cases o <;> decide

/-- Waarnaar andere bepalingen verwijzen als zij "artikel 35, vierde lid" noemen, op een bepaalde dag. -/
@[artikel "35" 4, artikel "35" 5]
inductive Art35_Inhoud where
  | openbaar | digitaalTeVolgen | deurenSluiten | besluitOverBeslotenheid | geheimhouding | apartVerslag
  deriving DecidableEq, Repr

/-- De inhoud van elk lid van art. 35, vóór en vanaf 1 januari 2027. -/
@[artikel "35"]
def art35_lid (op : Datum) (lid : Nat) : Option Art35_Inhoud :=
  (if art37_inwerking.nr ≤ op.nr then [Art35_Inhoud.openbaar, .digitaalTeVolgen, .deurenSluiten, .besluitOverBeslotenheid, .geheimhouding, .apartVerslag] else [.openbaar, .deurenSluiten, .besluitOverBeslotenheid, .geheimhouding, .apartVerslag])[lid - 1]?

/-- **Op 1 januari 2027 wijzen twee verwijzingen naar art. 35 naar het verkeerde lid.** Art. 55c lid 1 en de bijlage bij de Wet open overheid noemen lid 4 (en 5) voor geheimen uit een besloten vergadering. Dat klopt nu; na de vernummering staat de
geheimhouding in lid 5 en het aparte verslag in lid 6, en die verwijzingen past Stb. 2026, 409 niet aan. -/
@[verkeerdeVerwijzing in "55c" lid 1, staat "35" lid 4, bedoeld "35" lid 5 vanaf "2027-01-01"]
theorem art35_vernummering : art35_lid peildatum 4 = some .geheimhouding ∧ art35_lid peildatum 5 = some .apartVerslag ∧ art35_lid ⟨2027, 1, 1⟩ 4 = some .besluitOverBeslotenheid ∧ art35_lid ⟨2027, 1, 1⟩ 5 = some .geheimhouding ∧
    art35_lid ⟨2027, 1, 1⟩ 6 = some .apartVerslag ∧ art35_lid peildatum 6 = none ∧ art35_lid ⟨2027, 1, 1⟩ 2 = some .digitaalTeVolgen := by decide +kernel

end Wetgeving.Waterschapswet

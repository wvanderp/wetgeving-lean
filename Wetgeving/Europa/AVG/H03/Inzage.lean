import Basis.Verwijzing

/-!
# Algemene verordening gegevensbescherming, art. 15: recht van inzage

Bron: Verordening (EU) 2016/679, Nederlandse tekst (CELEX 32016R0679), opgehaald bij het
Publicatiebureau van de EU. Latere rectificaties zijn niet verwerkt.
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:32016R0679>

Art. 2.55 Wet BRP geeft voor de basisregistratie personen de termijn; de inhoud van het recht staat hier.
-/

namespace Wetgeving.AVG

/-- Art. 15 lid 1 onder a–h en lid 2: de informatie bij de inzage. -/
@[artikel "15"]
inductive Art15_Informatie where
  | doeleinden                -- a
  | categorieen               -- b
  | ontvangers                -- c
  | bewaartermijnOfCriteria   -- d
  | rechten                   -- e
  | klachtrecht               -- f
  /-- g: alleen als de gegevens niet bij de betrokkene zijn verzameld. -/
  | bron
  /-- h: alleen als er geautomatiseerde besluitvorming is. -/
  | geautomatiseerdeBesluitvorming
  /-- Lid 2: alleen bij doorgifte aan een derde land of internationale organisatie. -/
  | waarborgenDoorgifte
  deriving DecidableEq, Repr

/-- De verwerking waarover inzage wordt gevraagd. -/
@[artikel "15"]
structure Art15_Verwerking where
  /-- De verwerkingsverantwoordelijke verwerkt gegevens van de verzoeker. -/
  verwerkt : Bool
  bijBetrokkeneVerzameld : Bool := true
  geautomatiseerdeBesluitvorming : Bool := false
  doorgifte : Bool := false
  deriving DecidableEq, Repr

/-- Art. 15 lid 1–2: moet deze informatie worden gegeven? -/
@[artikel "15"]
def art15_verschuldigd (v : Art15_Verwerking) : Art15_Informatie → Bool
  | .bron => v.verwerkt && !v.bijBetrokkeneVerzameld
  | .geautomatiseerdeBesluitvorming => v.verwerkt && v.geautomatiseerdeBesluitvorming
  | .waarborgenDoorgifte => v.verwerkt && v.doorgifte
  | _ => v.verwerkt

/-- Alle soorten informatie van art. 15. -/
def Art15_Informatie.alle : List Art15_Informatie :=
  [.doeleinden, .categorieen, .ontvangers, .bewaartermijnOfCriteria, .rechten, .klachtrecht, .bron,
    .geautomatiseerdeBesluitvorming, .waarborgenDoorgifte]

/-- Het antwoord op een verzoek om inzage. -/
@[artikel "15"]
structure Art15_Antwoord where
  /-- Lid 1: uitsluitsel of er gegevens worden verwerkt. -/
  uitsluitsel : Bool
  informatie : List Art15_Informatie := []
  /-- Lid 3: een kopie van de verwerkte persoonsgegevens, voor zover dat geen afbreuk doet aan de rechten
  en vrijheden van anderen (lid 4). -/
  kopie : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt art. 2.55 Wet BRP.** Art. 15 lid 1–3: het antwoord geeft waar de betrokkene recht op heeft.
Uitsluitsel is altijd nodig, ook als er niets wordt verwerkt. -/
@[artikel "15"]
def art15_voldaan (v : Art15_Verwerking) (a : Art15_Antwoord) : Bool :=
  a.uitsluitsel && (!v.verwerkt || a.kopie) &&
    Art15_Informatie.alle.all fun i => !art15_verschuldigd v i || a.informatie.contains i

/-- Art. 15 lid 3: alleen voor bijkomende kopieën mag een redelijke vergoeding worden gevraagd. -/
@[artikel "15" 3]
def art15_lid3_vergoedingMogelijk (eerdereKopieen : Nat) : Bool := decide (1 ≤ eerdereKopieen)

/-- Worden er geen gegevens verwerkt, dan volstaat dat te zeggen. -/
example : art15_voldaan { verwerkt := false } { uitsluitsel := true } = true ∧
    art15_voldaan { verwerkt := true } { uitsluitsel := true } = false := by decide

end Wetgeving.AVG

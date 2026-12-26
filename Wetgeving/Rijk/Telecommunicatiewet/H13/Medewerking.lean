import Basis.Verwijzing

/-!
# Telecommunicatiewet, art. 13.2, 13.4 en 13.6: medewerking aan een tap en het verstrekken van gegevens

Bron: BWBR0009950, toestand 15 augustus 2026. Sinds 1 juli 2025 noemen art. 13.2 en 13.4 ook art. 13:3a van de Wet verplichte geestelijke
gezondheidszorg. <https://wetten.overheid.nl/BWBR0009950/2026-08-15>
-/

namespace Wetgeving.Telecommunicatiewet

/-- Wie een tap of gegevens vraagt. -/
@[artikel "13.2" 1, artikel "13.4" 1]
inductive Grondslag where
  /-- Een bevel of vordering op grond van dit artikel van het Wetboek van Strafvordering, zoals "126n". -/
  | strafvordering (artikel : String)
  /-- Art. 13:3a lid 1 Wvggz: iemand met verplichte zorg opsporen die in levensgevaar verkeert of een misdrijf dreigt te plegen. -/
  | verplichteZorg
  /-- De Wet op de inlichtingen- en veiligheidsdiensten 2017. -/
  | veiligheidsdiensten
  | ander
  deriving DecidableEq, Repr

/-- Wat er van de aanbieder wordt gevraagd. -/
@[artikel "13.2" 1, artikel "13.4" 1, artikel "13.4" 2, artikel "13.4" 3]
inductive Medewerking where
  /-- Art. 13.2: aftappen of opnemen. -/
  | tap
  /-- Art. 13.4 lid 1: gegevens over een gebruiker en zijn verkeer. -/
  | verkeersgegevens
  /-- Art. 13.4 lid 2: naam, adres, nummer en soort dienst. -/
  | gebruikersgegevens
  /-- Art. 13.4 lid 3: de gegevens achterhalen als de aanbieder ze niet heeft. -/
  | achterhalen
  deriving DecidableEq, Repr

/-- De artikelen van het Wetboek van Strafvordering die art. 13.4 noemt. Bij een tap (art. 13.2) is het hele wetboek genoeg: `none`. -/
@[artikel "13.4" 1, artikel "13.4" 2, artikel "13.4" 3]
def Medewerking.strafvordering : Medewerking → Option (List String)
  | .tap => none
  | .verkeersgegevens => some ["126n", "126na", "126u", "126ua"]
  | .gebruikersgegevens | .achterhalen => some ["126na", "126ua", "126zi"]

/-- Art. 13.2 en 13.4: is de aanbieder verplicht mee te werken? Alleen aanbieders van openbare netwerken en diensten. Lid 3 van art. 13.4
noemt de Wet verplichte geestelijke gezondheidszorg niet. -/
@[artikel "13.2" 1, artikel "13.2" 2, artikel "13.4" 1, artikel "13.4" 2, artikel "13.4" 3]
def medewerkingVerplicht (openbareAanbieder : Bool) (g : Grondslag) (m : Medewerking) : Bool :=
  openbareAanbieder && match g with
    | .strafvordering artikel => m.strafvordering.all (·.contains artikel)
    | .veiligheidsdiensten => true
    | .verplichteZorg => m != .achterhalen
    | .ander => false

/-- **Voor verplichte zorg hoeft een aanbieder niets uit te zoeken.** Hij verstrekt wat hij heeft; het achterhalen van art. 13.4 lid 3 geldt
alleen voor strafvordering en de veiligheidsdiensten. -/
theorem verplichteZorg_achterhalen (o : Bool) (m : Medewerking) :
    medewerkingVerplicht o .verplichteZorg m = true ↔ o = true ∧ m ≠ .achterhalen := by
  cases o <;> cases m <;> decide

/-- Art. 13.6 lid 2: vergoeding van administratie- en personeelskosten uit de rijkskas. Bij een tap noemt lid 2 een "bijzondere last" en een
toestemming voor de veiligheidsdiensten; bij gegevens elke vordering van art. 13.4 lid 1–3. Leeskeuze: een bevel van de officier is een
bijzondere last. -/
@[artikel "13.6" 2]
def art13_6_lid2_vergoeding (openbareAanbieder : Bool) (g : Grondslag) (m : Medewerking) : Bool :=
  medewerkingVerplicht openbareAanbieder g m

/-- Wie moet meewerken, krijgt zijn kosten vergoed; de voorzieningen betaalt hij zelf (art. 13.6 lid 1). -/
theorem vergoeding_bijPlicht (o : Bool) (g : Grondslag) (m : Medewerking) (h : medewerkingVerplicht o g m = true) :
    art13_6_lid2_vergoeding o g m = true := h

vereist WetVerplichteGeestelijkeGezondheidszorg art "13:3a" lid 1 voor Grondslag omdat "onderdelen b, c en d: tap en gegevens"

end Wetgeving.Telecommunicatiewet

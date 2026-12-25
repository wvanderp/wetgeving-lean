import Wetgeving.Rijk.WetOpenOverheid.H02.Reikwijdte
import Wetgeving.Rijk.WetOpenOverheid.H05.Openbaarheid
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Inzage

/-!
# Inzage in een civiele zaak en de Wet open overheid

Art. 194 lid 3 laat een overheid die zelf geen partij is, weigeren wat zij ook na een Woo-verzoek niet hoeft te geven. Hier vullen wij de uitkomst
van de Woo in.
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

open WetOpenOverheid (Passage Stukgegevens Belang)

/-- Art. 194 lid 3: het verzoek gaat over deze passage uit dit stuk. -/
@[artikel "194" 3]
def Inzageverzoek.overPassage (v : Inzageverzoek) (s : Stukgegevens) (p : Passage) : Inzageverzoek :=
  { v with publiekeInformatie := s.publiekeInformatie, wooHoeftNiet := !p.moetOpenbaar }

/-- **Alleen een overheid buiten het geschil kan zich achter de Woo verschuilen.** Is zij zelf partij, dan maakt het niet uit of het stuk openbaar
zou zijn. -/
theorem art194_overheidAlsPartij (v : Inzageverzoek) (s : Stukgegevens) (p q : Passage) (h : v.houderIsPartij = true) :
    (v.overPassage s p).moetGeven = (v.overPassage s q).moetGeven := by simp [Inzageverzoek.overPassage, Inzageverzoek.moetGeven, h]

/-- **Wat de Woo geheimhoudt, blijft ook voor de civiele rechter geheim** als de overheid geen partij is. -/
theorem art194_overheidAlsDerde (v : Inzageverzoek) (s : Stukgegevens) (p : Passage) (h : v.houderIsPartij = false)
    (hs : s.publiekeInformatie = true) (hp : p.moetOpenbaar = false) : (v.overPassage s p).moetGeven = false := by
  simp [Inzageverzoek.overPassage, Inzageverzoek.moetGeven, h, hs, hp]

/-- **Wie schade lijdt door uitstoot, krijgt de meetgegevens ook van een overheid die geen partij is**, welk belang van art. 5.1 Woo zij ook noemt. Zij
moet dan een grond uit art. 194 lid 2 hebben. -/
theorem art194_uitstoot (v : Inzageverzoek) (s : Stukgegevens) (l : List Belang) (h1 : v.verzoekerIsPartij = true)
    (h2 : v.bepaaldeGegevens = true) (h3 : v.voldoendeBelang = true) (h4 : v.eigenPersoonsgegevens = false) :
    (v.overPassage s { soort := .emissies, belangen := l }).moetGeven = (!v.verschoningsrecht && !v.gewichtigeRedenen) := by
  simp [Inzageverzoek.overPassage, Inzageverzoek.moetGeven, WetOpenOverheid.emissies_openbaar, h1, h2, h3, h4]

/-- De Woo vraagt geen belang, art. 194 wel. Voor openbare informatie is een Woo-verzoek dus de makkelijkste weg. -/
theorem art194_vraagtBelang (v : Inzageverzoek) (s : Stukgegevens) (h : v.voldoendeBelang = false) (hs : s.publiekeInformatie = true) :
    v.moetGeven = false ∧ WetOpenOverheid.art1_1_recht s false false = true := by
  simp [Inzageverzoek.moetGeven, WetOpenOverheid.art1_1_recht, h, hs]

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
